// An SSH client for tests/ssh_diff.rs, written with golang.org/x/crypto/ssh.
//
//	client list
//	    prints the algorithms the library runs, one "family name" per line.
//	client PORT FAMILY NAME
//	    logs in to 127.0.0.1:PORT as guest with the password "secret", with
//	    NAME the only algorithm of FAMILY it offers (kex, hostkey, cipher or
//	    mac; a MAC is tried under aes128-ctr, which needs one), runs
//	    "echo hello" and prints what it printed.
package main

import (
	"fmt"
	"os"
	"time"

	"golang.org/x/crypto/ssh"
)

func main() {
	if os.Args[1] == "list" {
		algorithms := ssh.SupportedAlgorithms()
		for family, names := range map[string][]string{
			"kex":     algorithms.KeyExchanges,
			"hostkey": algorithms.HostKeys,
			"cipher":  algorithms.Ciphers,
			"mac":     algorithms.MACs,
		} {
			for _, name := range names {
				fmt.Println(family, name)
			}
		}
		return
	}
	port, family, name := os.Args[1], os.Args[2], os.Args[3]
	config := &ssh.ClientConfig{
		User:            "guest",
		Auth:            []ssh.AuthMethod{ssh.Password("secret")},
		HostKeyCallback: ssh.InsecureIgnoreHostKey(),
		Timeout:         60 * time.Second,
	}
	switch family {
	case "kex":
		config.KeyExchanges = []string{name}
	case "hostkey":
		config.HostKeyAlgorithms = []string{name}
	case "cipher":
		config.Ciphers = []string{name}
	case "mac":
		config.Ciphers = []string{"aes128-ctr"}
		config.MACs = []string{name}
	default:
		fmt.Fprintln(os.Stderr, "no family", family)
		os.Exit(2)
	}
	client, err := ssh.Dial("tcp", "127.0.0.1:"+port, config)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	defer client.Close()
	session, err := client.NewSession()
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	out, err := session.Output("echo hello")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Print(string(out))
}
