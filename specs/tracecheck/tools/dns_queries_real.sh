#!/bin/bash
# Queries sent straight to a public DNS server, for a packet capture of the
# real exchanges (dns_capture_real.sh runs this under tcpdump).
# Usage: dns_queries_real.sh SET SERVER
#   SET resolver: about 120 queries for a recursive resolver (1.1.1.1, ...).
#   SET root:     a few queries for a root server (no recursion).
#   SET tld:      a few queries for a TLD server (no recursion).
#   SET auth:ZONE a few queries for an authoritative server of ZONE.
# Each line is one dig run with one retry-free attempt; dig falls back to TCP
# by itself when a UDP reply has TC set (RFC 7766 5), except with +ignore.
set -u
SET=$1
S=$2
D="dig -4 @$S +tries=1 +time=4"
q() { $D "$@" > /dev/null; sleep 0.05; }

resolver() {
  # A records of popular names, some behind CNAME chains.
  for n in google.com youtube.com facebook.com wikipedia.org amazon.com apple.com \
    microsoft.com github.com netflix.com cloudflare.com x.com linkedin.com reddit.com \
    instagram.com bing.com yahoo.com baidu.com zoom.us adobe.com mozilla.org \
    stackoverflow.com ietf.org rfc-editor.org iana.org debian.org python.org \
    rust-lang.org nytimes.com bbc.co.uk akamai.com; do
    q $n A
  done
  for n in www.microsoft.com www.amazon.com www.apple.com www.bbc.co.uk www.netflix.com \
    www.linkedin.com en.wikipedia.org www.paypal.com www.ebay.com www.office.com; do
    q $n A
  done
  q www.github.com CNAME
  q www.microsoft.com CNAME
  for n in google.com facebook.com wikipedia.org cloudflare.com github.com ietf.org \
    www.microsoft.com netflix.com apple.com mozilla.org; do
    q $n AAAA
  done
  for n in gmail.com outlook.com yahoo.com protonmail.com ietf.org github.com; do
    q $n MX
  done
  for n in google.com _dmarc.google.com cloudflare.com ietf.org example.com; do
    q $n TXT
  done
  for n in com org net uk google.com wikipedia.org .; do
    q $n NS
  done
  for n in example.com ietf.org cloudflare.com uk .; do
    q $n SOA
  done
  for n in _imaps._tcp.gmail.com _submission._tcp.gmail.com _xmpp-server._tcp.jabber.org \
    _matrix._tcp.matrix.org _autodiscover._tcp.outlook.com _caldavs._tcp.fastmail.com; do
    q $n SRV
  done
  for n in google.com github.com cloudflare.com letsencrypt.org; do
    q $n CAA
  done
  for n in cloudflare.com www.cloudflare.com google.com crypto.cloudflare.com; do
    q $n HTTPS
  done
  q _dns.resolver.arpa SVCB
  q 1.1.1.1.in-addr.arpa PTR
  q 8.8.8.8.in-addr.arpa PTR
  q 1.1.1.1.4.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.7.4.0.0.7.4.6.0.6.2.ip6.arpa PTR
  # DNSSEC: DO bit set (+dnssec), and CD (+cd).
  q . DNSKEY +dnssec
  q com DS +dnssec
  q com DNSKEY +dnssec
  q ietf.org A +dnssec
  q cloudflare.com DNSKEY +dnssec
  q cloudflare.com DS +dnssec
  q isc.org A +dnssec
  q isc.org A +dnssec +cd
  q example.com A +dnssec
  q no-such-name-3c1e.ietf.org A +dnssec
  q www.google.com DS +dnssec
  # NXDOMAIN and NODATA.
  q no-such-name-7f3a9.example.com A
  q no-such-name-91b2c.com A
  q www.no-such-tld-5d0e A
  q www.google.com MX
  q example.com SRV
  # Truncation: TC kept (+ignore), and TC then the TCP retry (RFC 7766 5).
  q . DNSKEY +dnssec +bufsize=512 +ignore
  q . DNSKEY +dnssec +bufsize=512
  q google.com TXT +noedns +ignore
  q google.com TXT +noedns
  q com DNSKEY +dnssec +bufsize=512
  # EDNS buffer sizes (RFC 6891 6.2.3 to 6.2.5).
  q . DNSKEY +dnssec +bufsize=1232
  q . DNSKEY +dnssec +bufsize=1400
  q . DNSKEY +dnssec +bufsize=4096
  q . DNSKEY +dnssec +bufsize=65535
  q google.com TXT +bufsize=512
  # Header and EDNS variants.
  q example.com A +noedns
  q example.com A +norecurse
  q example.com A +edns=1 +noednsneg
  q example.com A +nocookie
  q example.com A +nsid
  q example.com A +subnet=0.0.0.0/0
  q ExAmPlE.CoM A
  q WwW.WiKiPeDiA.OrG A
  q cloudflare.com ANY
  q example.com ANY
  # TCP: one query, and several on one connection (RFC 7766 6.2.1).
  q example.com A +tcp
  q . DNSKEY +dnssec +tcp
  $D +tcp +keepopen example.com A example.org A example.net AAAA > /dev/null
}

root() {
  q . SOA +norecurse
  q . NS +norecurse +dnssec
  q . DNSKEY +norecurse +dnssec +bufsize=1232
  q com NS +norecurse
  q example.com A +norecurse
  q www.no-such-tld-5d0e A +norecurse +dnssec
  q . DNSKEY +norecurse +dnssec +bufsize=512
  q . NS +norecurse +tcp
}

tld() {
  q google.com NS +norecurse
  q example.com DS +norecurse +dnssec
  q no-such-name-91b2c.com A +norecurse +dnssec
  q com SOA +norecurse
  q com DNSKEY +norecurse +dnssec +bufsize=512
}

auth() {
  local z=$1
  q $z SOA +norecurse
  q $z NS +norecurse
  q $z A +norecurse
  q www.$z A +norecurse
  q $z MX +norecurse
  q no-such-name-6a2d.$z A +norecurse
  q $z DNSKEY +norecurse +dnssec
}

case "$SET" in
  resolver) resolver ;;
  root) root ;;
  tld) tld ;;
  auth:*) auth "${SET#auth:}" ;;
  *) echo "unknown set $SET" >&2; exit 2 ;;
esac
