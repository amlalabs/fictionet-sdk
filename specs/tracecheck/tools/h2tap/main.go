// A recording relay for HTTP/2 trace checking. It accepts one connection at
// a time on 127.0.0.1:PORT and relays the application octets unchanged to
// UPSTREAM, keeping both byte streams. Each finished connection is appended
// to LOG as one JSON line: {"upstream", "c2s", "s2c"} with the octets in hex.
//
// Mode "plain": TCP on both sides (h2c with prior knowledge).
// Mode "tls": TLS on both sides, ALPN h2. The client side uses a throwaway
// self-signed certificate (the client must skip verification); the upstream
// side verifies the server normally. The relay sees the plaintext HTTP/2
// octets, which pass through unchanged, so client and server speak HTTP/2 to
// each other end to end.
//
// Usage: h2tap plain|tls PORT UPSTREAM_HOST:PORT LOG
package main

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/hex"
	"encoding/json"
	"io"
	"math/big"
	"net"
	"os"
	"sync"
	"time"
)

func selfSigned() tls.Certificate {
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		panic(err)
	}
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		Subject:      pkix.Name{CommonName: "h2tap"},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(24 * time.Hour),
		DNSNames:     []string{"localhost"},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		panic(err)
	}
	return tls.Certificate{Certificate: [][]byte{der}, PrivateKey: key}
}

type recorder struct {
	mu  sync.Mutex
	buf []byte
}

func (r *recorder) Write(p []byte) (int, error) {
	r.mu.Lock()
	r.buf = append(r.buf, p...)
	r.mu.Unlock()
	return len(p), nil
}

func pump(dst, src net.Conn, rec *recorder, done chan<- struct{}) {
	io.Copy(io.MultiWriter(dst, rec), src)
	if cw, ok := dst.(interface{ CloseWrite() error }); ok {
		cw.CloseWrite()
	}
	done <- struct{}{}
}

func main() {
	mode, port, upstream, logPath := os.Args[1], os.Args[2], os.Args[3], os.Args[4]
	var ln net.Listener
	var err error
	if mode == "tls" {
		ln, err = tls.Listen("tcp", "127.0.0.1:"+port, &tls.Config{
			Certificates: []tls.Certificate{selfSigned()},
			NextProtos:   []string{"h2"},
		})
	} else {
		ln, err = net.Listen("tcp", "127.0.0.1:"+port)
	}
	if err != nil {
		panic(err)
	}
	host, _, _ := net.SplitHostPort(upstream)
	for {
		client, err := ln.Accept()
		if err != nil {
			panic(err)
		}
		var up net.Conn
		if mode == "tls" {
			up, err = tls.Dial("tcp", upstream, &tls.Config{ServerName: host, NextProtos: []string{"h2"}})
		} else {
			up, err = net.Dial("tcp", upstream)
		}
		if err != nil {
			client.Close()
			continue
		}
		c2s, s2c := &recorder{}, &recorder{}
		done := make(chan struct{}, 2)
		go pump(up, client, c2s, done)
		go pump(client, up, s2c, done)
		<-done
		<-done
		client.Close()
		up.Close()
		line, _ := json.Marshal(map[string]string{
			"upstream": upstream, "c2s": hex.EncodeToString(c2s.buf), "s2c": hex.EncodeToString(s2c.buf)})
		f, err := os.OpenFile(logPath, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
		if err == nil {
			f.Write(append(line, '\n'))
			f.Close()
		}
	}
}
