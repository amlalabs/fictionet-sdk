//! The integration tests that run on any machine, one module per area. The
//! tests that need user namespaces, root or a tun device are in `tests/host`.

mod common;

mod allocations;
mod asn1_codec;
mod bodies_codec;
mod cme_unknown_enum;
mod codegen;
mod datagrams_codec;
mod db_codec;
mod decoder_modes;
mod dns;
mod formats_codec;
mod frames_codec;
mod grpc_codec;
mod h3_codec;
mod handoff_codec;
mod heap_measure;
mod hpack_codec;
mod http1;
mod http2_allocations;
mod http2_grpc;
mod http_resources;
mod industrial_codec;
mod interactive_codec;
mod json_schema;
mod jsonrpc_codec;
mod mail_codec;
mod media_codec;
mod messaging_codec;
mod net_resources;
mod protocol_primitives;
mod resp_codec;
mod rpc_codec;
mod rpc_nfs_codec;
mod rtp_rtcp_rules;
mod sbe_codegen;
mod sse_codec;
mod streams_codec;
mod tcp_observer;
mod text_codec;
mod websocket_costs;
mod wire_codec;
mod world_memory;
mod writer_allocation;
