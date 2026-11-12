"""Sends SSH messages one at a time after the key exchange, for
tests/ssh_diff.rs, and prints what the server sent back after each.

script.py HOST:PORT STEP...

paramiko runs the key exchange; after it, each STEP is one message:

    service:NAME              SERVICE_REQUEST for NAME
    ext-info-in-auth          the client's EXT_INFO, naming
                              ext-info-in-auth@openssh.com version 0
    none:USER                 USERAUTH_REQUEST, method "none"
    password:USER:PASSWORD    USERAUTH_REQUEST, method "password"
    publickey:USER:KEYFILE    USERAUTH_REQUEST, method "publickey", signed
                              with the Ed25519 key in KEYFILE

Prints one line for what came after the key exchange and one for each
step: the message numbers the server sent, with SERVICE_ACCEPT's service
name and DISCONNECT's reason and text. Then whether the server closed
the connection. A step is answered once the server has been quiet for a
second.
"""

import socket
import sys
import threading
import time

import paramiko
from paramiko.common import cMSG_USERAUTH_REQUEST
from paramiko.message import Message

QUIET = 1.0

# Messages the key exchange itself runs on, left to paramiko.
KEX = {20, 21} | set(range(30, 50))


class Recorder:
    def __init__(self):
        self.lock = threading.Condition()
        self.replies = []
        self.last = time.monotonic()

    def add(self, reply):
        with self.lock:
            self.replies.append(reply)
            self.last = time.monotonic()
            self.lock.notify_all()

    def sent(self):
        """The quiet second starts again once something has gone."""
        with self.lock:
            self.last = time.monotonic()

    def settle(self):
        """Waits for a quiet second and takes what came."""
        while True:
            with self.lock:
                wait = self.last + QUIET - time.monotonic()
                if wait <= 0:
                    taken, self.replies = self.replies, []
                    return taken
                self.lock.wait(wait)


def connect(address, recorder):
    host, port = address.rsplit(":", 1)
    sock = socket.create_connection((host, int(port)), timeout=60)
    transport = paramiko.Transport(sock)

    def record(number):
        def handler(m):
            if number == 6:
                recorder.add([number, m.get_text()])
            else:
                recorder.add([number])

        return handler

    for number in range(2, 256):
        if number not in KEX:
            transport._handler_table[number] = record(number)

    def disconnect(m):
        recorder.add([1, m.get_int(), m.get_text()])

    transport._parse_disconnect = disconnect
    transport.start_client(timeout=60)
    return transport


def string_message(*parts):
    m = Message()
    for part in parts:
        if isinstance(part, bool):
            m.add_boolean(part)
        elif isinstance(part, int):
            m.add_byte(bytes([part]))
        else:
            m.add_string(part)
    return m


def message(transport, step):
    kind, _, rest = step.partition(":")
    if kind == "service":
        return string_message(5, rest)
    if kind == "ext-info-in-auth":
        m = Message()
        m.add_byte(bytes([7]))
        m.add_int(1)
        m.add_string("ext-info-in-auth@openssh.com")
        m.add_string("0")
        return m
    if kind == "none":
        return string_message(50, rest, "ssh-connection", "none")
    if kind == "password":
        user, password = rest.split(":", 1)
        return string_message(
            50, user, "ssh-connection", "password", False, password
        )
    if kind == "publickey":
        user, path = rest.split(":", 1)
        key = paramiko.Ed25519Key.from_private_key_file(path)
        blob = key.asbytes()
        signed = Message()
        signed.add_string(transport.session_id)
        signed.add_byte(cMSG_USERAUTH_REQUEST)
        for part in (user, "ssh-connection", "publickey"):
            signed.add_string(part)
        signed.add_boolean(True)
        signed.add_string("ssh-ed25519")
        signed.add_string(blob)
        signature = key.sign_ssh_data(signed.asbytes(), "ssh-ed25519")
        m = string_message(
            50, user, "ssh-connection", "publickey", True, "ssh-ed25519"
        )
        m.add_string(blob)
        m.add_string(signature.asbytes())
        return m
    raise SystemExit(f"no step {step}")


def main():
    recorder = Recorder()
    transport = connect(sys.argv[1], recorder)
    recorder.sent()
    print("kex", recorder.settle())
    for step in sys.argv[2:]:
        if transport.is_active():
            transport._send_user_message(message(transport, step))
            recorder.sent()
        print(step.split(":", 1)[0], recorder.settle())
    print("closed", not transport.is_active())
    transport.close()


main()
