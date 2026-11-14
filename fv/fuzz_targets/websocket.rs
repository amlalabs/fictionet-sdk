//! Fictionet's WebSocket frames and messages meet RFC 6455 against a peer
//! that sends any bytes. See `src/websocket.rs`.
#![no_main]
libfuzzer_sys::fuzz_target!(|data: &[u8]| fictionet_fv::spec::run(
    &fictionet_fv::websocket::WebSocket,
    data
));
