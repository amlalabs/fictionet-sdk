"""Sends SSH messages one at a time after the key exchange, for
tests/ssh_diff.rs, and prints what the server sent back after each.

script.py HOST:PORT [client:VERSION] [host-keys:ALGORITHMS] [compression:zlib]
          STEP...

paramiko runs the key exchange, with VERSION as its version line,
offering only the comma-separated host key ALGORITHMS, and offering
zlib@openssh.com first, which compresses everything after
USERAUTH_SUCCESS, when the first steps name them; after it, each STEP is
one message:

    service:NAME              SERVICE_REQUEST for NAME
    service-bytes:HEX         SERVICE_REQUEST for the name in HEX
    info-response             USERAUTH_INFO_RESPONSE with no answers
    bare:NUMBER               a message with nothing but its NUMBER
    hex:HEX                   a message whose payload is the bytes in HEX
    with-key:BEFORE:KEYFILE:AFTER
                              a message whose payload is the bytes in
                              hex BEFORE, the public key blob of the
                              Ed25519 key in KEYFILE as a string, then the
                              bytes in hex AFTER
    ignore:LENGTH             IGNORE carrying LENGTH zero bytes
    kexinit                   paramiko's KEXINIT, which starts a key
                              exchange paramiko runs if the server answers
    kexinit-then:STEP         paramiko's KEXINIT, and STEP's message at
                              once after it, before the server answers
    ext-info-in-auth          the client's EXT_INFO, naming
                              ext-info-in-auth@openssh.com version 0
    none:USER[:SERVICE]       USERAUTH_REQUEST, method "none", for
                              SERVICE (ssh-connection when not named)
    password:USER:PASSWORD    USERAUTH_REQUEST, method "password"
    publickey:USER:KEYFILE    USERAUTH_REQUEST, method "publickey", signed
                              with the Ed25519 key in KEYFILE
    named-key:NAME:KEYFILE:AFTER
                              a publickey probe for ubuntu by ssh-ed25519
                              with the key in KEYFILE, its blob naming its
                              type as the hex NAME, then the bytes in hex
                              AFTER
    bound-as:NAME:KEYFILE     a host-bound probe for ubuntu with the key in
                              KEYFILE, naming the server's host key with
                              its type named as the hex NAME
    sig-name:NAME:KEYFILE     a signed publickey request for ubuntu whose
                              signature blob names its algorithm as the hex
                              NAME
    signed:SENT:SIGNED:KEYFILE
                              the same, but with the user, service and
                              algorithm in SENT, and a signature over
                              those in SIGNED, each three hex strings
                              joined by commas, and a fourth for the byte
                              that says a signature follows when it is
                              not 01
    prove:REPLY:KEYS          GLOBAL_REQUEST hostkeys-prove-00@openssh.com,
                              wanting a reply if REPLY is 1, for KEYS of
                              those the server announced: "all", "none",
                              "rsa" (its RSA key), "padded" (the RSA key
                              with a byte after it in its string),
                              "trailing" (the Ed25519 key, then a byte
                              that is no string) or "broken" (two bytes
                              that are no string)
    prove-many:COUNT:TYPE     GLOBAL_REQUEST hostkeys-prove-00@openssh.com,
                              wanting a reply, for the announced key of
                              TYPE named COUNT times
    prove-as:ENCODING         GLOBAL_REQUEST hostkeys-prove-00@openssh.com,
                              wanting a reply, for one announced key
                              written another way, as ENCODINGS names it;
                              its signature is checked against the key as
                              announced

Prints one line for what came after the key exchange and one for each
step: the message numbers the server sent, with SERVICE_ACCEPT's service
name, DISCONNECT's reason and text (bytes that are not UTF-8 escaped), a
GLOBAL_REQUEST's name, whether it wants a reply, and the type of each host
key a hostkeys-00@openssh.com request carries, and for a REQUEST_SUCCESS
to a proof, the algorithm of each signature, whether it proves its key,
and how many bytes are left after them. A KEXINIT step's line ends with
whether the key exchange it started has finished. Then whether the
server closed the connection. A step is answered once the server has
been quiet for a second. While a key exchange the script started is
unfinished, as when the server never answers it, steps go out at once,
where paramiko would hold them until the exchange ends.
"""

import socket
import sys
import threading
import time

import paramiko
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import padding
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
        # The host key blobs the server announced, in its order.
        self.announced = []
        # The host key blobs the last proof was asked for.
        self.proving = []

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


def text(m):
    return m.get_string().decode("utf-8", "backslashreplace")


def global_request(m, recorder):
    name = text(m)
    reply = m.get_boolean()
    keys = []
    if name == "hostkeys-00@openssh.com":
        while m.get_remainder():
            blob = m.get_binary()
            recorder.announced.append(blob)
            keys.append(text(Message(blob)))
    return [80, name, reply, keys]


KEYS = {
    "ssh-rsa": paramiko.RSAKey,
    "ecdsa-sha2-nistp256": paramiko.ECDSAKey,
    "ssh-ed25519": paramiko.Ed25519Key,
}


def proves(blob, signature, signed):
    """Whether `signature` is `blob`'s key's over `signed`. paramiko no
    longer checks SHA-1 RSA signatures, so those are checked here."""
    key = KEYS[text(Message(blob))](data=blob)
    m = Message(signature)
    if m.get_text() != "ssh-rsa":
        return key.verify_ssh_sig(signed, Message(signature))
    try:
        key.key.verify(m.get_binary(), signed, padding.PKCS1v15(), hashes.SHA1())
        return True
    except InvalidSignature:
        return False


def request_success(m, transport, recorder):
    """The algorithm of each signature, and whether it proves the host
    key asked for in its place."""
    signatures = []
    for blob in recorder.proving:
        if not m.get_remainder():
            break
        signature = m.get_binary()
        signed = string_message(
            "hostkeys-prove-00@openssh.com", transport.session_id, blob
        ).asbytes()
        proved = proves(blob, signature, signed)
        signatures.append([text(Message(signature)), proved])
    return [81, signatures, len(m.get_remainder())]


def connect(address, recorder, version, host_keys, compression):
    host, port = address.rsplit(":", 1)
    sock = socket.create_connection((host, int(port)), timeout=60)
    transport = paramiko.Transport(sock)
    if version is not None:
        transport.local_version = version
    if host_keys is not None:
        transport.get_security_options().key_types = tuple(host_keys.split(","))
    if compression is not None:
        transport.use_compression(True)

    def record(number):
        def handler(m):
            if number == 6:
                recorder.add([number, text(m)])
            elif number == 52 and compression is not None:
                # What paramiko's own authentication does on success:
                # zlib@openssh.com starts after it.
                transport._auth_trigger()
                recorder.add([number])
            elif number == 80:
                recorder.add(global_request(m, recorder))
            elif number == 81:
                recorder.add(request_success(m, transport, recorder))
            else:
                recorder.add([number])

        return handler

    for number in range(2, 256):
        if number not in KEX:
            transport._handler_table[number] = record(number)

    def disconnect(m):
        recorder.add([1, m.get_int(), text(m)])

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


def announced(recorder, kind):
    """The announced host key blob of type `kind`."""
    return next(b for b in recorder.announced if text(Message(b)) == kind)


def prove(recorder, reply, keys):
    m = string_message(80, "hostkeys-prove-00@openssh.com", reply == "1")
    if keys == "all":
        recorder.proving = list(recorder.announced)
    elif keys == "rsa":
        recorder.proving = [announced(recorder, "ssh-rsa")]
    elif keys == "padded":
        recorder.proving = [announced(recorder, "ssh-rsa") + b"\x00"]
    elif keys == "trailing":
        recorder.proving = [announced(recorder, "ssh-ed25519")]
    elif keys in ("broken", "none"):
        recorder.proving = []
    else:
        raise SystemExit(f"no keys {keys}")
    for blob in recorder.proving:
        m.add_string(blob)
    if keys == "trailing":
        m.add_bytes(b"\x01")
    elif keys == "broken":
        m.add_bytes(b"\x00\x00")
    return m


def compressed(point):
    """An uncompressed EC point compressed (SEC1 section 2.3.3)."""
    half = (len(point) - 1) // 2
    return bytes([2 + (point[-1] & 1)]) + point[1 : 1 + half]


# Each names the type of the announced key it writes another way, and
# what it writes for the key's strings in their place: the name, then for
# RSA e and n, for Ed25519 the key, for ECDSA the curve and the point.
ENCODINGS = {
    "rsa-sha2-256": ("ssh-rsa", lambda name, e, n: [b"rsa-sha2-256", e, n]),
    "rsa-short-name": ("ssh-rsa", lambda name, e, n: [b"rSa", e, n]),
    "rsa-nul": ("ssh-rsa", lambda name, e, n: [name + b"\0", e, n]),
    "rsa-two-nuls": ("ssh-rsa", lambda name, e, n: [name + b"\0\0", e, n]),
    "rsa-zeros": ("ssh-rsa", lambda name, e, n: [name, b"\0\0\0" + e, b"\0" + n]),
    "rsa-zeros-2049": ("ssh-rsa", lambda name, e, n: [name, e, n.rjust(2049, b"\0")]),
    "rsa-zeros-2050": ("ssh-rsa", lambda name, e, n: [name, e, n.rjust(2050, b"\0")]),
    "rsa-negative": ("ssh-rsa", lambda name, e, n: [name, e, n.lstrip(b"\0")]),
    "ed25519-short-name": ("ssh-ed25519", lambda name, key: [b"ED25519", key]),
    "ed25519-lower-case": ("ssh-ed25519", lambda name, key: [b"ed25519", key]),
    "ed25519-short": ("ssh-ed25519", lambda name, key: [name, key[:-1]]),
    "ecdsa-short-name": (
        "ecdsa-sha2-nistp256",
        lambda name, curve, point: [b"ECDSA", curve, point],
    ),
    "ecdsa-curve-nul": (
        "ecdsa-sha2-nistp256",
        lambda name, curve, point: [name, curve + b"\0", point],
    ),
    "ecdsa-compressed": (
        "ecdsa-sha2-nistp256",
        lambda name, curve, point: [name, curve, compressed(point)],
    ),
}


def prove_as(recorder, encoding):
    kind, write = ENCODINGS[encoding]
    blob = announced(recorder, kind)
    strings = Message(blob)
    parts = []
    while strings.get_remainder():
        parts.append(strings.get_binary())
    recorder.proving = [blob]
    written = Message()
    for part in write(*parts):
        written.add_string(part)
    m = string_message(80, "hostkeys-prove-00@openssh.com", True)
    m.add_string(written.asbytes())
    return m


def signed_request(transport, sent, signed, path):
    """A publickey USERAUTH_REQUEST with the user, service and algorithm
    in SENT, signed with the Ed25519 key in PATH over those in SIGNED."""
    key = paramiko.Ed25519Key.from_private_key_file(path)
    blob = key.asbytes()
    data = Message()
    data.add_string(transport.session_id)
    data.add_byte(cMSG_USERAUTH_REQUEST)
    user, service, algorithm, flag = (*signed, b"\x01")[:4]
    for part in (user, service, b"publickey"):
        data.add_string(part)
    data.add_byte(flag)
    data.add_string(algorithm)
    data.add_string(blob)
    signature = key.sign_ssh_data(data.asbytes(), "ssh-ed25519")
    user, service, algorithm, flag = (*sent, b"\x01")[:4]
    m = string_message(50, user, service, b"publickey")
    m.add_byte(flag)
    m.add_string(algorithm)
    m.add_string(blob)
    m.add_string(signature.asbytes())
    return m


def message(transport, recorder, step):
    kind, _, rest = step.partition(":")
    if kind == "service":
        return string_message(5, rest)
    if kind == "service-bytes":
        return string_message(5, bytes.fromhex(rest))
    if kind == "info-response":
        m = Message()
        m.add_byte(bytes([61]))
        m.add_int(0)
        return m
    if kind == "bare":
        return string_message(int(rest))
    if kind == "hex":
        m = Message()
        m.add_bytes(bytes.fromhex(rest))
        return m
    if kind == "with-key":
        before, path, after = rest.split(":", 2)
        blob = paramiko.Ed25519Key.from_private_key_file(path).asbytes()
        m = Message()
        m.add_bytes(bytes.fromhex(before))
        m.add_string(blob)
        m.add_bytes(bytes.fromhex(after))
        return m
    if kind == "named-key":
        name, path, after = rest.split(":", 2)
        blob = Message(paramiko.Ed25519Key.from_private_key_file(path).asbytes())
        blob.get_binary()
        renamed = Message()
        renamed.add_string(bytes.fromhex(name))
        renamed.add_bytes(blob.get_remainder())
        m = string_message(
            50, b"ubuntu", b"ssh-connection", b"publickey", False, b"ssh-ed25519"
        )
        m.add_string(renamed.asbytes())
        m.add_bytes(bytes.fromhex(after))
        return m
    if kind == "bound-as":
        name, path = rest.split(":", 1)
        blob = paramiko.Ed25519Key.from_private_key_file(path).asbytes()
        host = Message(transport.get_remote_server_key().asbytes())
        host.get_binary()
        renamed = Message()
        renamed.add_string(bytes.fromhex(name))
        renamed.add_bytes(host.get_remainder())
        m = string_message(
            50,
            b"ubuntu",
            b"ssh-connection",
            b"publickey-hostbound-v00@openssh.com",
            False,
            b"ssh-ed25519",
        )
        m.add_string(blob)
        m.add_string(renamed.asbytes())
        return m
    if kind == "sig-name":
        name, path = rest.split(":", 1)
        fields = (b"ubuntu", b"ssh-connection", b"ssh-ed25519")
        m = signed_request(transport, fields, fields, path)
        request = Message(m.asbytes())
        request.get_byte()
        parts = [request.get_binary() for _ in range(3)]
        flag = request.get_byte()
        algorithm, blob, signature = (request.get_binary() for _ in range(3))
        signature = Message(signature)
        signature.get_binary()
        renamed = Message()
        renamed.add_string(bytes.fromhex(name))
        renamed.add_string(signature.get_binary())
        m = string_message(50, *parts)
        m.add_byte(flag)
        m.add_string(algorithm)
        m.add_string(blob)
        m.add_string(renamed.asbytes())
        return m
    if kind == "ignore":
        return string_message(2, bytes(int(rest)))
    if kind == "prove":
        reply, keys = rest.split(":", 1)
        return prove(recorder, reply, keys)
    if kind == "prove-as":
        return prove_as(recorder, rest)
    if kind == "prove-many":
        count, kind = rest.split(":", 1)
        recorder.proving = [announced(recorder, kind)] * int(count)
        m = string_message(80, "hostkeys-prove-00@openssh.com", True)
        for blob in recorder.proving:
            m.add_string(blob)
        return m
    if kind == "ext-info-in-auth":
        m = Message()
        m.add_byte(bytes([7]))
        m.add_int(1)
        m.add_string("ext-info-in-auth@openssh.com")
        m.add_string("0")
        return m
    if kind == "none":
        user, _, service = rest.partition(":")
        return string_message(50, user, service or "ssh-connection", "none")
    if kind == "password":
        user, password = rest.split(":", 1)
        return string_message(
            50, user, "ssh-connection", "password", False, password
        )
    if kind == "publickey":
        user, path = rest.split(":", 1)
        fields = (user.encode(), b"ssh-connection", b"ssh-ed25519")
        return signed_request(transport, fields, fields, path)
    if kind == "signed":
        sent, signed, path = rest.split(":", 2)
        sent, signed = (
            tuple(bytes.fromhex(part) for part in fields.split(","))
            for fields in (sent, signed)
        )
        return signed_request(transport, sent, signed, path)
    raise SystemExit(f"no step {step}")


def main():
    recorder = Recorder()
    steps = sys.argv[2:]
    options = {}
    while steps and steps[0].split(":", 1)[0] in ("client", "host-keys", "compression"):
        name, value = steps.pop(0).split(":", 1)
        options[name] = value
    transport = connect(
        sys.argv[1],
        recorder,
        options.get("client"),
        options.get("host-keys"),
        options.get("compression"),
    )
    recorder.sent()
    print("kex", recorder.settle())
    for step in steps:
        kind, _, rest = step.partition(":")
        if transport.is_active():
            if kind == "kexinit":
                transport._send_kex_init()
            elif kind == "kexinit-then":
                then = message(transport, recorder, rest)
                transport._send_kex_init()
                transport._send_message(then)
            elif transport.clear_to_send.is_set():
                transport._send_user_message(message(transport, recorder, step))
            else:
                transport._send_message(message(transport, recorder, step))
            recorder.sent()
        replies = recorder.settle()
        if kind in ("kexinit", "kexinit-then"):
            print(kind, replies, "rekeyed", transport.clear_to_send.is_set())
        else:
            print(kind, replies)
    print("closed", not transport.is_active())
    transport.close()


main()
