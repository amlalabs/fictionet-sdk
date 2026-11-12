"""Logs in and starts a shell on a terminal, as bots built on paramiko do
with invoke_shell, for tests/ssh_diff.rs.

login.py HOST:PORT USER KEYFILE TERM STEP...

Logs in as USER with the Ed25519 key in KEYFILE, asks for a TERM terminal
of 80 by 24, or none when TERM is "-", and starts a shell. Prints in hex,
one line each, what the server sent until it was quiet for two seconds,
then what it sent back after each STEP (bytes, in hex) until it was quiet
for one second.
"""

import socket
import sys

import paramiko


def received(channel, quiet):
    channel.settimeout(quiet)
    data = b""
    while True:
        try:
            chunk = channel.recv(65536)
        except socket.timeout:
            return data
        if not chunk:
            return data
        data += chunk


address, user, keyfile, term = sys.argv[1:5]
host, port = address.rsplit(":", 1)
sock = socket.create_connection((host, int(port)), timeout=60)
transport = paramiko.Transport(sock)
transport.start_client(timeout=60)
transport.auth_publickey(user, paramiko.Ed25519Key.from_private_key_file(keyfile))
channel = transport.open_session()
if term != "-":
    channel.get_pty(term=term, width=80, height=24)
channel.invoke_shell()
print(received(channel, 2.0).hex())
for step in sys.argv[5:]:
    channel.sendall(bytes.fromhex(step))
    print(received(channel, 1.0).hex())
transport.close()
