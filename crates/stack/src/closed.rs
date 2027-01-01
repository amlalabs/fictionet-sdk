//! Every way past the interface and its sockets to the stack under them, each
//! refused by the compiler.
//!
//! The interface and its sockets, which a program has:
//!
//! ```
//! use fictionet_stack::iface::InterfaceOf;
//! use fictionet_stack::sockets::SocketSet;
//! ```
//!
//! The link and IP under an interface (`Stack`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::Stack;
//! ```
//!
//! What takes IP's records (`Upper`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::Upper;
//! ```
//!
//! TCP and UDP with no socket set (`Transports`):
//!
//! ```compile_fail,E0432
//! use fictionet_stack::Transports;
//! ```
//!
//! A frame of the link's or IP's own (`LowerStep`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::LowerStep;
//! ```
//!
//! A planned Ethernet frame (`EthPlan`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::EthPlan;
//! ```
//!
//! A planned IP packet (`IpPlan`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::IpPlan;
//! ```
//!
//! A planned frame of the link's own (`LinkPlan`):
//!
//! ```compile_fail,E0432
//! use fictionet_stack::LinkPlan;
//! ```
//!
//! A planned packet of IP's own (`IpOnlyPlan`):
//!
//! ```compile_fail,E0432
//! use fictionet_stack::IpOnlyPlan;
//! ```
//!
//! IP's next packet (`IpStep`):
//!
//! ```compile_fail,E0432
//! use fictionet_stack::IpStep;
//! ```
//!
//! TCP's next segment, on Ethernet (`TcpEthStep`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::TcpEthStep;
//! ```
//!
//! TCP's next segment, on bare IP (`TcpIpStep`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::TcpIpStep;
//! ```
//!
//! UDP's next datagram, on Ethernet (`UdpEthStep`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::UdpEthStep;
//! ```
//!
//! UDP's next datagram, on bare IP (`UdpIpStep`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::UdpIpStep;
//! ```
//!
//! What `connect` reads of the interface (`Context`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::iface::Context;
//! ```
//!
//! The stack, to read (`stack`):
//!
//! ```compile_fail,E0599
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! fn reach<LM: Memory, IM: IpMemory>(iface: &mut InterfaceOf<LM, IM>) {
//!     let _ = iface.stack();
//! }
//! ```
//!
//! The stack, to change (`stack_mut`):
//!
//! ```compile_fail,E0599
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! fn reach<LM: Memory, IM: IpMemory>(iface: &mut InterfaceOf<LM, IM>) {
//!     let _ = iface.stack_mut();
//! }
//! ```
//!
//! The context, to change (`context`):
//!
//! ```compile_fail,E0599
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! fn reach<LM: Memory, IM: IpMemory>(iface: &mut InterfaceOf<LM, IM>) {
//!     let _ = iface.context();
//! }
//! ```
//!
//! The context, to read (`context_ref`):
//!
//! ```compile_fail,E0599
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! fn reach<LM: Memory, IM: IpMemory>(iface: &mut InterfaceOf<LM, IM>) {
//!     let _ = iface.context_ref();
//! }
//! ```
//!
//! Both (`context_and_stack`):
//!
//! ```compile_fail,E0599
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! fn reach<LM: Memory, IM: IpMemory>(iface: &mut InterfaceOf<LM, IM>) {
//!     let _ = iface.context_and_stack();
//! }
//! ```
//!
//! A part of a poll's work (`poll_maintenance`):
//!
//! ```compile_fail,E0599
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! fn reach<LM: Memory, IM: IpMemory>(iface: &mut InterfaceOf<LM, IM>) {
//!     let _ = iface.poll_maintenance();
//! }
//! ```
//!
//! Another part (`sync_sockets`):
//!
//! ```compile_fail,E0624
//! # use fictionet_layer_ip::Memory as IpMemory;
//! # use fictionet_layer_link::Memory;
//! # use fictionet_stack::iface::InterfaceOf;
//! # use fictionet_stack::sockets::{SocketSet, TcpMemory, UdpMemory};
//! fn reach<LM: Memory, IM: IpMemory, TM: TcpMemory, UM: UdpMemory>(
//!     iface: &InterfaceOf<LM, IM>,
//!     sockets: &mut SocketSet<TM, UM>,
//! ) {
//!     iface.sync_sockets(sockets);
//! }
//! ```
//!
//! Another set's table in the place of this one's (`&mut` to a table):
//!
//! ```compile_fail,E0596
//! # use fictionet_stack::sockets::{SocketSet, TcpMemory, UdpMemory};
//! fn reach<TM: TcpMemory, UM: UdpMemory>(one: &mut SocketSet<TM, UM>, two: &mut SocketSet<TM, UM>) {
//!     core::mem::swap(&mut *one.tcp_mut(), &mut *two.tcp_mut());
//! }
//! ```
//!
//! The same of the UDP tables:
//!
//! ```compile_fail,E0596
//! # use fictionet_stack::sockets::{SocketSet, TcpMemory, UdpMemory};
//! fn reach<TM: TcpMemory, UM: UdpMemory>(one: &mut SocketSet<TM, UM>, two: &mut SocketSet<TM, UM>) {
//!     core::mem::swap(&mut *one.udp_mut(), &mut *two.udp_mut());
//! }
//! ```
//!
//! What the interface computes its times with (`facade`):
//!
//! ```compile_fail,E0603
//! use fictionet_stack::facade;
//! ```
