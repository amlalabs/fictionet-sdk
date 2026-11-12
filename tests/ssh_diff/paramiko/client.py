"""An SSH client for tests/ssh_diff.rs, written with paramiko.

client.py list
    prints the algorithms paramiko runs, one "family name" per line.
client.py PORT FAMILY NAME
    logs in to 127.0.0.1:PORT as guest with the password "secret", with
    NAME the only algorithm of FAMILY it offers (kex, hostkey, cipher, mac
    or compression; a MAC is tried under aes128-ctr, which needs one),
    runs "echo hello" and prints what it printed.
client.py PORT shell
    logs in the same way, asks for a terminal, starts a shell, types
    "echo hello" into it and prints what came back.
client.py PORT retry PASSWORD...
    on one connection, as guest, tries the "none" method, then each
    PASSWORD in turn until one is taken, then runs "echo hello" and prints
    what it printed. paramiko asks for the ssh-userauth service again
    before each try.
"""

import socket
import sys

import paramiko


def supported():
    t = paramiko.Transport
    families = {
        "kex": t._preferred_kex,
        "hostkey": t._preferred_keys,
        "cipher": t._preferred_ciphers,
        "mac": t._preferred_macs,
        "compression": ("zlib@openssh.com", "zlib", "none"),
    }
    for family, names in families.items():
        for name in names:
            print(family, name)


def run(port, family, name):
    sock = socket.create_connection(("127.0.0.1", port), timeout=60)
    transport = paramiko.Transport(sock)
    options = transport.get_security_options()
    if family == "kex":
        options.kex = [name]
    elif family == "hostkey":
        options.key_types = [name]
    elif family == "cipher":
        options.ciphers = [name]
    elif family == "mac":
        options.ciphers = ["aes128-ctr"]
        options.digests = [name]
    elif family == "compression":
        transport.use_compression(name != "none")
        options.compression = [name]
    else:
        raise SystemExit(f"no family {family}")
    transport.start_client(timeout=60)
    transport.auth_password("guest", "secret")
    channel = transport.open_session()
    channel.exec_command("echo hello")
    out = channel.makefile("rb").read()
    channel.recv_exit_status()
    transport.close()
    sys.stdout.write(out.decode())


def shell(port):
    sock = socket.create_connection(("127.0.0.1", port), timeout=60)
    transport = paramiko.Transport(sock)
    transport.start_client(timeout=60)
    transport.auth_password("guest", "secret")
    channel = transport.open_session()
    channel.get_pty()
    channel.invoke_shell()
    channel.sendall(b"echo hello\n")
    out = channel.makefile("rb").read()
    channel.recv_exit_status()
    transport.close()
    sys.stdout.write(out.decode())


def retry(port, passwords):
    sock = socket.create_connection(("127.0.0.1", port), timeout=60)
    transport = paramiko.Transport(sock)
    transport.start_client(timeout=60)
    try:
        transport.auth_none("guest")
    except paramiko.BadAuthenticationType:
        pass
    for password in passwords:
        try:
            transport.auth_password("guest", password)
            break
        except paramiko.AuthenticationException:
            pass
    channel = transport.open_session()
    channel.exec_command("echo hello")
    out = channel.makefile("rb").read()
    channel.recv_exit_status()
    transport.close()
    sys.stdout.write(out.decode())


if sys.argv[1] == "list":
    supported()
elif sys.argv[2] == "shell":
    shell(int(sys.argv[1]))
elif sys.argv[2] == "retry":
    retry(int(sys.argv[1]), sys.argv[3:])
else:
    run(int(sys.argv[1]), sys.argv[2], sys.argv[3])
