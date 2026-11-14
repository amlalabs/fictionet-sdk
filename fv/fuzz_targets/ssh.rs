//! Fictionet's SSH server against a client the input steers keeps RFC
//! 4253, 4252 and 4254. See `src/ssh.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(&fictionet_fv::ssh::Ssh, data));
