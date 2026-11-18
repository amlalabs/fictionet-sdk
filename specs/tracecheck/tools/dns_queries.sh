#!/bin/bash
# Queries sent through a recording relay (dns_relay.py) on 127.0.0.1:$1.
# Each line is one dig run; the relay keeps the octets.
set -u
P=$1
D="dig @127.0.0.1 -p $P +tries=1 +time=4"
$D example.com A > /dev/null
$D example.com AAAA > /dev/null
$D ExAmPlE.CoM A > /dev/null
$D example.com MX > /dev/null
$D example.com TXT > /dev/null
$D example.com NS > /dev/null
$D example.com SOA > /dev/null
$D no-such-name-7f3a9.example.com A > /dev/null
$D www.microsoft.com A > /dev/null
$D cloudflare.com HTTPS > /dev/null
$D google.com CAA > /dev/null
$D _imaps._tcp.gmail.com SRV > /dev/null
$D 1.1.1.1.in-addr.arpa PTR > /dev/null
$D cloudflare.com A +dnssec > /dev/null
$D example.com A +noedns > /dev/null
$D example.com A +norecurse > /dev/null
$D example.com A +edns=1 > /dev/null
$D example.com A +tcp > /dev/null
$D google.com TXT +bufsize=512 +ignore +noedns > /dev/null
$D google.com TXT +tcp > /dev/null
