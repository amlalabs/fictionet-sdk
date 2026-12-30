// Go's net/http client. The arguments are the server's Unix socket and then,
// for each request, the method, the target, "chunked" or "length", the file
// with the content, and the field lines in one argument, each with LF at its
// end. For each response it prints the code and the field "seen", and it
// writes the content to the file got0, got1 and so on.
package main

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"strings"
	"time"
)

func check(err error) {
	if err != nil {
		log.Fatal(err)
	}
}

func main() {
	client := http.Client{
		Transport: &http.Transport{
			DisableCompression:    true,
			ExpectContinueTimeout: time.Minute,
			DialContext: func(context.Context, string, string) (net.Conn, error) {
				return net.Dial("unix", os.Args[1])
			},
		},
		CheckRedirect: func(*http.Request, []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
	asks := os.Args[2:]
	for i := 0; i*5 < len(asks); i++ {
		ask := asks[i*5 : i*5+5]
		content, err := os.ReadFile(ask[3])
		check(err)
		request, err := http.NewRequest(ask[0], "http://example.test"+ask[1], bytes.NewReader(content))
		check(err)
		if ask[2] == "chunked" {
			request.ContentLength = -1
		}
		// Without this it sends a User-Agent of its own.
		request.Header.Set("User-Agent", "")
		for _, line := range strings.Split(strings.TrimSuffix(ask[4], "\n"), "\n") {
			if name, value, found := strings.Cut(line, ":"); found {
				request.Header.Add(name, value)
			}
		}
		response, err := client.Do(request)
		check(err)
		content, err = io.ReadAll(response.Body)
		check(err)
		check(os.WriteFile(fmt.Sprint("got", i), content, 0o600))
		fmt.Println(response.StatusCode, response.Header.Get("seen"))
	}
}
