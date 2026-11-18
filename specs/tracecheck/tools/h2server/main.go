// A local HTTP/2 server for trace checking: Go's net/http, cleartext
// HTTP/2 with prior knowledge (h2c) on 127.0.0.1:PORT.
//
// Paths: /small (a short body), /medium (20000 octets, more than one
// DATA frame), /big (200000 octets, so flow control and
// WINDOW_UPDATE come into play), /headers (many response fields),
// /echo (echoes the request body), /trailers (a response with trailers).
//
// Usage: h2server PORT
package main

import (
	"io"
	"net/http"
	"os"
	"strings"
)

func main() {
	mux := http.NewServeMux()
	mux.HandleFunc("/small", func(w http.ResponseWriter, r *http.Request) {
		io.WriteString(w, "hello\n")
	})
	mux.HandleFunc("/big", func(w http.ResponseWriter, r *http.Request) {
		w.Write([]byte(strings.Repeat("x", 200000)))
	})
	mux.HandleFunc("/medium", func(w http.ResponseWriter, r *http.Request) {
		w.Write([]byte(strings.Repeat("m", 20000)))
	})
	mux.HandleFunc("/headers", func(w http.ResponseWriter, r *http.Request) {
		for i := 0; i < 20; i++ {
			w.Header().Add("X-Trace-Field", strings.Repeat("v", 10*i))
		}
		io.WriteString(w, "fields\n")
	})
	mux.HandleFunc("/echo", func(w http.ResponseWriter, r *http.Request) {
		io.Copy(w, r.Body)
	})
	mux.HandleFunc("/trailers", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Trailer", "X-Done")
		io.WriteString(w, "body\n")
		w.Header().Set("X-Done", "yes")
	})
	var protocols http.Protocols
	protocols.SetUnencryptedHTTP2(true)
	srv := &http.Server{Addr: "127.0.0.1:" + os.Args[1], Handler: mux, Protocols: &protocols}
	if err := srv.ListenAndServe(); err != nil {
		panic(err)
	}
}
