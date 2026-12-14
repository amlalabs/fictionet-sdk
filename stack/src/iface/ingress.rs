//! The poll's ingress: each frame the device received, up the stack to
//! the sockets.

use super::{InterfaceOf, PollIngressSingleResult};
use crate::device::Device;
use crate::sockets::{SocketSet, TcpMemory, UdpMemory};
use crate::time::Instant;

impl<const R: usize, const MB: usize> InterfaceOf<R, MB> {
    /// Drains the device's received frames; whether there was one.
    #[allow(
        clippy::inline_always,
        reason = "keeps the poll fused in each medium's body"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub(crate) fn receive_frames<
        D: Device + ?Sized,
        TM: TcpMemory,
        UM: UdpMemory,
        const IS_IP: bool,
        const ACQUIRING: bool,
    >(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> bool {
        let mut received = false;
        while let Some(frame) = device.receive(timestamp) {
            socket_set.udp_tx_empty = false;
            if ACQUIRING {
                self.stack.deliver_frame(socket_set, frame);
            } else if IS_IP {
                self.stack.deliver_frame_ip(socket_set, frame);
            } else {
                self.stack.deliver_frame_eth(socket_set, frame);
            }
            device.release();
            received = true;
        }
        received
    }

    /// Delivers one frame and settles the work it brought.
    #[inline]
    fn socket_ingress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory, const ACQUIRING: bool>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        let acquiring = ACQUIRING && self.prepare_sockets_bootstrap(socket_set);
        let Some(frame) = device.receive(timestamp) else {
            return PollIngressSingleResult::None;
        };
        let udp_before = socket_set.udp.rx_total();
        socket_set.arrived_changed = false;
        socket_set.udp_tx_empty = false;
        if ACQUIRING {
            self.stack.set_acquiring4(acquiring);
            self.stack.deliver_frame(socket_set, frame);
            self.stack.set_acquiring4(false);
        } else {
            self.stack.deliver_frame(socket_set, frame);
        }
        device.release();
        let _ = self.pull_phase(socket_set, false);
        let changed = socket_set.arrived_changed
            | socket_set.finish_poll(self.stack.last_now())
            | (socket_set.udp.rx_total() != udp_before);
        if changed {
            PollIngressSingleResult::SocketStateChanged
        } else {
            PollIngressSingleResult::PacketProcessed
        }
    }

    #[cold]
    #[inline(never)]
    fn acquisition_ingress<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        let _ = self.prepare_sockets_bootstrap(socket_set);
        let _ = self.pull_phase(socket_set, false);
        self.socket_ingress::<D, TM, UM, true>(timestamp, device, socket_set)
    }

    /// Takes at most one frame the device received.
    pub fn poll_ingress_single<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        socket_set: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        let eff_ts = self.advance_time(timestamp);
        if self.changed {
            self.routes_due();
        }
        if socket_set.config_gen != self.stack.config_gen() {
            if socket_set.has_ipv4_bootstrap() {
                return self.acquisition_ingress(eff_ts, device, socket_set);
            }
            self.sync_sockets_slow(socket_set);
        }
        let _ = self.pull_phase(socket_set, false);
        self.socket_ingress::<D, TM, UM, false>(eff_ts, device, socket_set)
    }
}
