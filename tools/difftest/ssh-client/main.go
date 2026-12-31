// Command ssh-client is a client over golang.org/x/crypto/ssh that does what
// the difftest part `ssh` asks of every client: it logs in over a Unix socket,
// runs a command with its standard input, and ends with the command's status.
package main

import (
	"bytes"
	"encoding/binary"
	"errors"
	"flag"
	"io"
	"log"
	"net"
	"os"
	"slices"
	"sync"

	"golang.org/x/crypto/ssh"
)

var (
	socket    = flag.String("socket", "", "the server's Unix socket")
	user      = flag.String("user", "", "the user to log in as")
	password  = flag.String("password", "", "the user's password")
	kex       = flag.String("kex", "", "the key exchange method")
	cipher    = flag.String("cipher", "", "the cipher")
	mac       = flag.String("mac", "", "the MAC")
	rekey     = flag.Uint64("rekey", 0, "octets after which to exchange keys again")
	subsystem = flag.Bool("subsystem", false, "the command names a subsystem")
	alive     = flag.Bool("alive", false, "ask first whether the server is alive")
	many      = flag.Int("many", 1, "sessions at once, printed one after the other")
	unread    = flag.Int("unread", 0, "octets that another session gets first, whose command never reads")
)

// result is what one session gave.
type result struct {
	stdout, stderr bytes.Buffer
	status         int
	err            error
}

// start asks for the shell, the subsystem or the command.
func start(channel ssh.Channel) error {
	name, command := "exec", flag.Arg(0)
	switch {
	case *subsystem:
		name = "subsystem"
	case command == "":
		name = "shell"
	}
	var payload []byte
	if command != "" {
		payload = ssh.Marshal(struct{ Command string }{command})
	}
	accepted, err := channel.SendRequest(name, true, payload)
	if err == nil && !accepted {
		err = errors.New(name + " refused")
	}
	return err
}

// session runs the command once.
func session(client *ssh.Client, input []byte) (done result) {
	channel, requests, err := client.OpenChannel("session", nil)
	if err != nil {
		done.err = err
		return done
	}
	defer channel.Close()
	if done.err = start(channel); done.err != nil {
		return done
	}
	go func() {
		// The command may end before it has read everything.
		channel.Write(input)
		channel.CloseWrite()
	}()
	var streams sync.WaitGroup
	streams.Go(func() { io.Copy(&done.stdout, channel) })
	streams.Go(func() { io.Copy(&done.stderr, channel.Stderr()) })
	done.status = 255
	for request := range requests {
		if request.Type == "exit-status" {
			done.status = int(binary.BigEndian.Uint32(request.Payload))
		}
	}
	streams.Wait()
	return done
}

// fill opens a session that isn't read, and writes octets to it in packets of 100.
func fill(client *ssh.Client, octets int) error {
	channel, requests, err := client.OpenChannel("session", nil)
	if err != nil {
		return err
	}
	go ssh.DiscardRequests(requests)
	command := ssh.Marshal(struct{ Command string }{"sleep infinity"})
	if _, err := channel.SendRequest("exec", true, command); err != nil {
		return err
	}
	for packet := range slices.Chunk(make([]byte, octets), 100) {
		if _, err := channel.Write(packet); err != nil {
			return err
		}
	}
	return nil
}

func login(keys []ssh.Signer) (*ssh.Client, error) {
	config := ssh.ClientConfig{User: *user, HostKeyCallback: ssh.InsecureIgnoreHostKey()}
	config.KeyExchanges = []string{*kex}
	config.Ciphers = []string{*cipher}
	config.MACs = []string{*mac}
	config.RekeyThreshold = *rekey
	if *password != "" {
		config.Auth = append(config.Auth, ssh.Password(*password))
	}
	if len(keys) > 0 {
		config.Auth = append(config.Auth, ssh.PublicKeys(keys...))
	}
	stream, err := net.Dial("unix", *socket)
	if err != nil {
		return nil, err
	}
	conn, channels, requests, err := ssh.NewClientConn(stream, "fictionet", &config)
	if err != nil {
		return nil, err
	}
	return ssh.NewClient(conn, channels, requests), nil
}

func run(keys []ssh.Signer) (int, error) {
	client, err := login(keys)
	if err != nil {
		return 255, err
	}
	defer client.Close()
	input, err := io.ReadAll(os.Stdin)
	if err != nil {
		return 255, err
	}
	if *alive {
		// RFC 4254 section 4: any answer shows that the server is there.
		if _, _, err := client.SendRequest("keepalive@openssh.com", true, nil); err != nil {
			return 255, err
		}
	}
	if *unread > 0 {
		if err := fill(client, *unread); err != nil {
			return 255, err
		}
	}
	results := make([]result, *many)
	var sessions sync.WaitGroup
	for i := range results {
		sessions.Go(func() { results[i] = session(client, input) })
	}
	sessions.Wait()
	status := 0
	for i := range results {
		done := &results[i]
		if done.err != nil {
			return 255, done.err
		}
		os.Stdout.Write(done.stdout.Bytes())
		os.Stderr.Write(done.stderr.Bytes())
		status = max(status, done.status)
	}
	return status, nil
}

func main() {
	log.SetFlags(0)
	var keys []ssh.Signer
	flag.Func("key", "the file of a private key of the user's; may be given again", func(name string) error {
		text, err := os.ReadFile(name)
		if err != nil {
			return err
		}
		signer, err := ssh.ParsePrivateKey(text)
		keys = append(keys, signer)
		return err
	})
	flag.Parse()
	status, err := run(keys)
	if err != nil {
		log.Print(err)
	}
	os.Exit(status)
}
