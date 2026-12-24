package main

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

const walMaxLineBytes = 16 * 1024 * 1024

// WAL provides crash-safe fsynced JSONL append and deterministic replay.
type WAL struct {
	path string
	file *os.File
}

func OpenWAL(path string) (*WAL, error) {
	dir := filepath.Dir(path)
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return nil, fmt.Errorf("create wal dir: %w", err)
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return nil, fmt.Errorf("open wal: %w", err)
	}
	return &WAL{path: path, file: f}, nil
}

func ReadWAL(path string) ([]WalRecord, error) {
	f, err := os.Open(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil, nil
		}
		return nil, fmt.Errorf("read wal: %w", err)
	}
	defer f.Close()

	var records []WalRecord
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), walMaxLineBytes)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var rec WalRecord
		if err := json.Unmarshal([]byte(line), &rec); err != nil {
			return nil, fmt.Errorf("parse wal line %d: %w", lineNo, err)
		}
		records = append(records, rec)
	}
	if err := sc.Err(); err != nil {
		return nil, fmt.Errorf("scan wal: %w", err)
	}
	return records, nil
}

func (w *WAL) Append(seq uint64, tsMs int64, kind string, payload any, kernel any) error {
	pRaw, err := json.Marshal(payload)
	if err != nil {
		return fmt.Errorf("marshal wal payload: %w", err)
	}
	kRaw, err := json.Marshal(kernel)
	if err != nil {
		return fmt.Errorf("marshal wal kernel: %w", err)
	}
	rec := WalRecord{
		Seq:     seq,
		TsMs:    tsMs,
		Kind:    kind,
		Payload: pRaw,
		Kernel:  kRaw,
	}
	line, err := json.Marshal(rec)
	if err != nil {
		return fmt.Errorf("marshal wal record: %w", err)
	}
	line = append(line, '\n')
	if _, err := w.file.Write(line); err != nil {
		return fmt.Errorf("write wal: %w", err)
	}
	if err := w.file.Sync(); err != nil {
		return fmt.Errorf("fsync wal: %w", err)
	}
	return nil
}

func (w *WAL) Close() error {
	if w == nil || w.file == nil {
		return nil
	}
	return w.file.Close()
}
