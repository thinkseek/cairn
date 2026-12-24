package main

import (
	"context"
	"flag"
	"log"
	"net/http"
	"os"
	"os/signal"
	"syscall"
	"time"
)

func main() {
	addr := flag.String("addr", "127.0.0.1:18080", "HTTP listen address")
	walPath := flag.String("wal", "/tmp/cairnx.wal.jsonl", "path to JSONL write-ahead log")
	webDir := flag.String("web-dir", "../../web", "path to static web assets")
	kernelDir := flag.String("kernel-dir", "../../cairn-out", "path to cairn-out directory")
	flag.Parse()

	engine, err := NewEngine(*walPath, *kernelDir)
	if err != nil {
		log.Fatalf("init engine: %v", err)
	}
	defer func() {
		if err := engine.Close(); err != nil {
			log.Printf("close engine: %v", err)
		}
	}()

	rec := engine.Reconcile()
	log.Printf("cairnx-engine-go ready addr=%s wal=%s state_seq=%d drift=%d net_oi=%d",
		*addr, *walPath, rec.StateSeq, rec.DriftCents, rec.NetOpenInterest)

	srv := &http.Server{
		Addr:              *addr,
		Handler:           NewServer(engine, *webDir, *kernelDir).Handler(),
		ReadHeaderTimeout: 5 * time.Second,
	}

	stop := make(chan os.Signal, 1)
	signal.Notify(stop, syscall.SIGINT, syscall.SIGTERM)
	go func() {
		<-stop
		ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		_ = srv.Shutdown(ctx)
	}()

	if err := srv.ListenAndServe(); err != nil && err != http.ErrServerClosed {
		log.Fatalf("http server: %v", err)
	}
}
