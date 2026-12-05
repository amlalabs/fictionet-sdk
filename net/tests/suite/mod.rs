mod any_ip;
mod arp_wait_deferred;
#[cfg(feature = "socket-dhcpv4")]
mod dhcp_client_frames;
#[cfg(feature = "socket-dhcpv4")]
mod dhcp_server;
#[cfg(feature = "socket-dhcpv4")]
mod dhcpv4;
#[cfg(all(feature = "socket-dhcpv4", feature = "socket-dns"))]
mod dhcpv4_dns;
#[cfg(feature = "socket-dns")]
mod dns;
#[cfg(feature = "socket-dns")]
mod dns_server;
#[cfg(feature = "socket-dns")]
mod dns_server_transport;
#[cfg(feature = "socket-dns")]
mod dns_tcp_link;
#[cfg(feature = "socket-tcp-cubic")]
mod goodput_recovery;
mod http1_byte_stream;
mod link_mss;
mod malformed_packets;
mod open_stack_init;
mod pair;
mod polling_and_wakers;
mod smoltcp_api;
mod stack_stress;
mod tcp_close;
mod tcp_endpoint_boundaries;
mod udp_path_mtu;
mod udp_smoltcp;
mod v6;
