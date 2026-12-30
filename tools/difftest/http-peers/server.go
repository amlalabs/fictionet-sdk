// The common application on Go's net/http server, on the Unix socket that the
// argument names.
package main

import (
	"encoding/hex"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
)

func groups(parts ...string) string {
	var out strings.Builder
	for _, part := range parts {
		out.WriteString(hex.EncodeToString([]byte(part)) + ".")
	}
	return out.String()
}

func fields(header http.Header) string {
	var out strings.Builder
	for name, values := range header {
		out.WriteString(groups(name, strings.Join(values, ", ")))
	}
	return out.String()
}

func answer(w http.ResponseWriter, r *http.Request) {
	content, err := io.ReadAll(r.Body)
	if err != nil {
		w.Header().Set("Connection", "close")
		w.WriteHeader(http.StatusBadRequest)
		return
	}
	version := strings.TrimPrefix(r.Proto, "HTTP/")
	w.Header().Set("seen", groups(r.Method, r.RequestURI, version, r.Host, string(content))+
		fields(r.Header)+"-"+fields(r.Trailer))
	status, framing, length := 200, "length", 3
	if reply := strings.Split(r.RequestURI, "/"); len(reply) == 5 && reply[1] == "r" {
		status, _ = strconv.Atoi(reply[2])
		framing = reply[3]
		length, _ = strconv.Atoi(reply[4])
	}
	empty := status == 204 || status == 304
	if framing == "length" && !empty {
		w.Header().Set("Content-Length", strconv.Itoa(length))
	}
	if framing == "close" {
		w.Header().Set("Connection", "close")
	}
	w.WriteHeader(status)
	if framing != "length" {
		w.(http.Flusher).Flush()
	}
	if empty || r.Method == "HEAD" {
		return
	}
	letters := "abcdefghijklmnopqrstuvwxyz"
	io.WriteString(w, strings.Repeat(letters, length/26+1)[:length])
}

func main() {
	listener, err := net.Listen("unix", os.Args[1])
	if err != nil {
		log.Fatal(err)
	}
	server := http.Server{
		Handler:                      http.HandlerFunc(answer),
		DisableGeneralOptionsHandler: true,
		ErrorLog:                     log.New(io.Discard, "", 0),
	}
	log.Fatal(server.Serve(listener))
}
