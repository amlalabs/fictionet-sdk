// Looks names up with Go's own stub resolver (net.Resolver with PreferGo),
// sending every query to one server, so a recording relay sees the octets.
//
// Usage: goresolve SERVER:PORT NAME...
package main

import (
	"context"
	"fmt"
	"net"
	"os"
	"time"
)

func main() {
	server := os.Args[1]
	r := &net.Resolver{
		PreferGo: true,
		Dial: func(ctx context.Context, network, _ string) (net.Conn, error) {
			d := net.Dialer{Timeout: 4 * time.Second}
			return d.DialContext(ctx, network, server)
		},
	}
	ctx := context.Background()
	for _, name := range os.Args[2:] {
		addrs, err := r.LookupHost(ctx, name)
		fmt.Println("host", name, addrs, err)
		mx, err := r.LookupMX(ctx, name)
		fmt.Println("mx", name, len(mx), err)
		txt, err := r.LookupTXT(ctx, name)
		fmt.Println("txt", name, len(txt), err)
	}
}
