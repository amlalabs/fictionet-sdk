# Checks for web apps

Run every test that uses somebody else's client in a fresh network
namespace with only loopback. This includes curl, Git, gh, PyGithub,
dpaste-ts, snoowrap and browsers. Start the example server and the
client inside the same namespace. A host override, proxy setting or
request hook alone can still let a client reach the real service.

Fetch build dependencies before entering the namespace. For example,
from the root of the repository on Linux, run the paste tests with

```sh
cargo fetch --locked
unshare -Urn sh -ec '
    ip link set lo up
    ip -brief link
    cargo test --offline --locked -p fictionet-web-app-paste
'
```

For an interactive check, use `unshare -Urn sh`, bring up `lo` with
`ip link set lo up`, and check that `ip -brief link` lists only `lo`
before starting either end. If isolation fails, stop. Use synthetic
accounts and content. Do not attach another interface or supply real
credentials.
