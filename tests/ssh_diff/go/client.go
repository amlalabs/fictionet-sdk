// An SSH client for tests/ssh_diff.rs, written with golang.org/x/crypto/ssh.
//
//	client list
//	    prints the algorithms the library runs, one "family name" per line.
//	client PORT FAMILY NAME
//	    logs in to 127.0.0.1:PORT as guest with the password "secret", with
//	    NAME the only algorithm of FAMILY it offers (kex, hostkey, cipher or
//	    mac; a MAC is tried under aes128-ctr, which needs one), runs
//	    "echo hello" and prints what it printed.
//	client PORT shell
//	    logs in the same way, asks for a terminal, starts a shell, types
//	    "echo hello" into it and prints what came back.
package main

import (
	"bytes"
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
	port, family := os.Args[1], os.Args[2]
	config := &ssh.ClientConfig{
		User:            "guest",
		Auth:            []ssh.AuthMethod{ssh.Password("secret")},
		HostKeyCallback: ssh.InsecureIgnoreHostKey(),
		Timeout:         60 * time.Second,
	}
	switch family {
	case "shell":
	case "kex":
		config.KeyExchanges = []string{os.Args[3]}
	case "hostkey":
		config.HostKeyAlgorithms = []string{os.Args[3]}
	case "cipher":
		config.Ciphers = []string{os.Args[3]}
	case "mac":
		config.Ciphers = []string{"aes128-ctr"}
		config.MACs = []string{os.Args[3]}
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
	if family == "shell" {
		shell(session)
		return
	}
	out, err := session.Output("echo hello")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	fmt.Print(string(out))
}

func shell(session *ssh.Session) {
	check := func(err error) {
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
	check(session.RequestPty("xterm", 24, 80, ssh.TerminalModes{ssh.ECHO: 0}))
	stdin, err := session.StdinPipe()
	check(err)
	var out bytes.Buffer
	session.Stdout = &out
	check(session.Shell())
	_, err = stdin.Write([]byte("echo hello\n"))
	check(err)
	check(session.Wait())
	fmt.Print(out.String())
}
