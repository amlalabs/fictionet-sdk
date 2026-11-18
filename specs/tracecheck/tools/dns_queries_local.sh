#!/bin/bash
# Queries for the local authoritative server (zone tc.test), sent through a
# recording relay (dns_relay.py) on 127.0.0.1:$1.
set -u
P=$1
D="dig @127.0.0.1 -p $P +tries=1 +time=4"
$D tc.test SOA > /dev/null
$D tc.test NS > /dev/null
$D tc.test MX > /dev/null
$D www.tc.test A > /dev/null
$D WwW.Tc.TeSt AAAA > /dev/null
$D web.tc.test ANY > /dev/null
$D _http._tcp.tc.test SRV > /dev/null
$D x.wild.tc.test A > /dev/null
$D alias.tc.test A > /dev/null
$D nothere.tc.test A > /dev/null
$D web.tc.test MX > /dev/null
$D host.sub.tc.test A > /dev/null
$D ptr.tc.test PTR > /dev/null
$D caa.tc.test CAA > /dev/null
$D big.tc.test TXT +bufsize=512 +ignore > /dev/null
$D big.tc.test TXT +ignore +noedns > /dev/null
$D big.tc.test TXT +tcp > /dev/null
$D www.tc.test A +noedns > /dev/null
$D www.tc.test A +edns=1 +noednsneg > /dev/null
$D www.tc.test A +opcode=2 > /dev/null
$D outside.example.org A > /dev/null
$D tc.test AXFR > /dev/null
$D www.tc.test A +tcp +keepopen > /dev/null
