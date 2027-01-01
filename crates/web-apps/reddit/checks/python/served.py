"""The site as `examples/serve.rs` serves it, and apps that log in to it."""

import http.client
import itertools
import json
import os
import re
import socket
import subprocess
import tempfile
import urllib.parse
from pathlib import Path

_mapping = Path("/proc/self/uid_map").read_text().split()
if (
    len(_mapping) != 3
    or _mapping[::2] != ["0", "1"]
    or socket.if_nameindex() != [(1, "lo")]
    or "UP" not in json.loads(subprocess.check_output(["ip", "-j", "link", "show", "lo"]))[0]["flags"]
):
    raise RuntimeError("Run under unshare -Urn with only loopback up")

_lookup = socket.getaddrinfo


def _local(host, *args, **kwargs):
    if host in ("reddit.test", "api.reddit.test"):
        host = "127.0.0.1"
    return _lookup(host, *args, **kwargs)


socket.getaddrinfo = _local
PORT = 8124
SITE = f"http://reddit.test:{PORT}"
API = f"http://api.reddit.test:{PORT}"
PASSWORD = "pass word 1"
CALLBACK = "http://localhost:9/callback"

# How many requests each user of an app can make in ten minutes.
REQUESTS = 5000

_crate = Path(__file__).resolve().parents[2]
_numbers = itertools.count(1)
_server = None


def start():
    """Serves the example with a limit for requests."""
    global _server
    example = json.loads((_crate / "examples/sample/start.json").read_text())
    directory = tempfile.TemporaryDirectory()
    beginning = Path(directory.name)
    (beginning / "start.json").write_text(json.dumps({**example, "requests": REQUESTS}))
    (beginning / "pictures").symlink_to(_crate / "examples/sample/pictures")
    program = os.environ.get("SERVE", _crate.parents[2] / "target/debug/examples/serve")
    process = subprocess.Popen([program, beginning, str(PORT), "--loopback"], stdout=subprocess.PIPE)
    if not process.stdout.readline():
        raise RuntimeError(f"Server exited with {process.wait()}")
    _server = process, directory


def stop():
    process, directory = _server
    process.kill()
    process.wait()
    process.stdout.close()
    directory.cleanup()


def fresh(name):
    """`name` with a number that no other has."""
    return f"{name}{next(_numbers)}"


class Browser:
    """A user who signed up in a browser."""

    def __init__(self, name):
        self.name = name
        self.cookie = ""
        form = {"user": name, "passwd": PASSWORD}
        status, headers, page = self.send("POST", "/post/register", form)
        assert status == 303, page
        self.cookie = headers["Set-Cookie"].split(";")[0]

    def send(self, method, path, form=None):
        connection = http.client.HTTPConnection("reddit.test", PORT)
        headers = {"Host": f"reddit.test:{PORT}", "Cookie": self.cookie}
        body = urllib.parse.urlencode(form or {})
        connection.request(method, path, body, headers)
        reply = connection.getresponse()
        answer = reply.status, dict(reply.getheaders()), reply.read().decode()
        connection.close()
        return answer

    def app(self, kind):
        """Registers an app of `kind`, and gives how it logs in."""
        form = {"name": fresh("app"), "app_type": kind, "redirect_uri": CALLBACK}
        assert self.send("POST", "/post/app", form)[0] == 303
        # The app that was made last is the last on the page.
        page = self.send("GET", "/prefs/apps")[2].split("<article")[-1]
        codes = re.findall("<code>(.*?)</code>", page)
        secret = None if kind == "installed" else codes[1]
        return {
            "client_id": codes[0],
            "client_secret": secret,
            "user_agent": "check",
            "reddit_url": SITE,
            "oauth_url": API,
            "check_for_updates": False,
        }

    def script(self):
        """How a script of the user logs in as the user."""
        return {**self.app("script"), "username": self.name, "password": PASSWORD}

    def allow(self, url):
        """Allows an app what it asks for at `url`. Where that leads."""
        path = url.removeprefix(SITE)
        status, _, page = self.send("GET", path)
        assert status == 200 and "would like to connect" in page, page
        asked = dict(urllib.parse.parse_qsl(path.split("?")[1]))
        form = {**asked, "authorize": "Allow"}
        return self.send("POST", "/api/v1/authorize", form)[1]["Location"]
