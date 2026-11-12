// Command h2server serves HTTP/2 with prior knowledge (h2c) with the server
// in golang.org/x/net/http2, so the x/net version its module file pins is
// the one under test, not the copy bundled in net/http.
//
// Every request is answered the same way: the handler reads the request
// body, waits for a simulated backend, and answers 200 with a short body.
// The wait does not watch the request's context, as a handler blocked on a
// backend call does not.
package main

import (
	"flag"
	"io"
	"log"
	"net"
	"net/http"
	"time"

	"golang.org/x/net/http2"
)

func main() {
	listen := flag.String("listen", "127.0.0.1:8080", "address to listen on")
	backend := flag.Duration("backend", 100*time.Millisecond, "simulated backend latency per request")
	flag.Parse()

	ln, err := net.Listen("tcp", *listen)
	if err != nil {
		log.Fatal(err)
	}
	handler := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		_, _ = io.Copy(io.Discard, r.Body)
		time.Sleep(*backend)
		_, _ = w.Write([]byte("ok\n"))
	})
	server := &http2.Server{}
	for {
		conn, err := ln.Accept()
		if err != nil {
			log.Fatal(err)
		}
		go server.ServeConn(conn, &http2.ServeConnOpts{Handler: handler})
	}
}
