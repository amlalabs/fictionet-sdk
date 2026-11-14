//! Fictionet's DNS wire codec, names, serial numbers, zones and
//! authoritative answers meet RFC 1034, RFC 1035, RFC 1982, RFC 2308 and
//! the RFCs after them, on any message and any zone. See `src/dns.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(&fictionet_fv::dns::Dns, data));
