//! What a program sets and reads of the interface's link and IP.

use fictionet_core::Address;
use fictionet_layer_ip::Memory as IpMemory;
use fictionet_layer_link::{Medium, Memory as LinkMemory};

use super::InterfaceOf;
use crate::sockets::{SocketSet, TcpMemory, UdpMemory};
use core::time::Duration;

impl<LM: LinkMemory, IM: IpMemory> InterfaceOf<LM, IM> {
    /// The link's medium, that of the device the interface was made on.
    #[must_use]
    pub const fn medium(&self) -> Medium {
        self.stack.medium()
    }

    /// The hardware address: the link's on Ethernet, none on IP.
    #[must_use]
    pub const fn hardware_addr(&self) -> Option<[u8; 6]> {
        self.stack.hardware_addr()
    }

    /// Sets the hardware address: on Ethernet one neither all-zero nor a
    /// group, on IP none. `false`, with nothing changed, for any other.
    pub const fn set_hardware_addr(&mut self, address: Option<[u8; 6]>) -> bool {
        self.stack.set_hardware_addr(address)
    }

    /// The longest frame the interface takes, link header included and the
    /// Ethernet FCS left out.
    #[must_use]
    pub const fn receive_limit(&self) -> usize {
        self.stack.receive_limit()
    }

    /// Sets the longest frame the interface takes, apart from the transmit
    /// MTU.
    pub const fn set_receive_limit(&mut self, limit: usize) {
        self.stack.set_receive_limit(limit);
    }

    /// The packet reassembly timeout, or the longest duration when its
    /// milliseconds do not fit one.
    #[must_use]
    pub const fn reassembly_timeout(&self) -> Duration {
        self.stack.reassembly_timeout()
    }

    /// Sets the packet reassembly timeout to the milliseconds of `timeout`, a
    /// part of one as a whole one: `false`, and the timeout kept, when that is
    /// zero.
    #[must_use]
    pub const fn set_reassembly_timeout(&mut self, timeout: Duration) -> bool {
        self.stack.set_reassembly_timeout(timeout)
    }

    /// Whether [`Self::set_any_ip`] is on.
    #[must_use]
    pub const fn any_ip(&self) -> bool {
        self.stack.any_ip()
    }

    /// Joins an IPv4 multicast group, whose `IGMPv2` Membership Report goes
    /// at the next poll; whether it is joined.
    pub const fn join_group4(&mut self, group: u32) -> bool {
        self.stack.join_group4(group)
    }

    /// Joins an IPv6 multicast group, whose `MLDv2` Report goes at the next
    /// poll; whether it is joined.
    pub const fn join_group6(&mut self, group: u128) -> bool {
        self.stack.join_group6(group)
    }

    /// Leaves an IPv4 multicast group, whose `IGMPv2` Leave Group goes at the
    /// next poll; `false` for one not joined.
    pub const fn leave_group4(&mut self, group: u32) -> bool {
        self.stack.leave_group4(group)
    }

    /// Leaves an IPv6 multicast group, whose `MLDv2` Report goes at the next
    /// poll; `false` for one not joined.
    pub const fn leave_group6(&mut self, group: u128) -> bool {
        self.stack.leave_group6(group)
    }

    /// Whether the interface joined the IPv4 multicast group `group`.
    #[must_use]
    pub const fn has_group4(&self, group: u32) -> bool {
        self.stack.has_group4(group)
    }

    /// Whether the interface joined the IPv6 multicast group `group`.
    #[must_use]
    pub const fn has_group6(&self, group: u128) -> bool {
        self.stack.has_group6(group)
    }

    /// Of the addresses the host holds now, the one to send to `remote` from
    /// (RFC 1122 sections 3.3.4.3 and 4.1.3.5, RFC 6724 section 5), if it
    /// holds one of the family. An IPv6 address under test or found to be a
    /// duplicate is not held (RFC 4862 sections 5.4 and 5.4.5).
    #[must_use]
    pub fn source_for(&self, remote: Address) -> Option<Address> {
        self.stack.source_for(remote)
    }

    /// The largest datagram IP takes in and sends between `local` and
    /// `remote`, UDP header included (RFC 1122 section 3.4 `GET_MAXSIZES`).
    #[must_use]
    pub fn udp_max_sizes(&self, local: Address, remote: Address, tos: u8) -> (usize, usize) {
        self.stack.udp_max_sizes(local, remote, tos)
    }

    /// Learns that the IPv4 neighbor `address` is at the link address
    /// `link` (RFC 826's merge, as for an ARP packet from it), so a
    /// datagram to it goes there with no ARP request: a DHCP server's reply
    /// to the address it gives a client that cannot answer ARP for it yet
    /// (RFC 2131 section 4.1: "the server unicasts DHCPOFFER and DHCPACK
    /// messages to the client's hardware address and 'yiaddr' address").
    /// The sockets may then send what waited, as after an ARP packet the
    /// link took.
    pub fn learn_neighbour4<TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        socket_set: &mut SocketSet<TM, UM>,
        address: u32,
        link: [u8; 6],
    ) {
        self.stack.learn_neighbour4(socket_set, address, link);
    }
}
