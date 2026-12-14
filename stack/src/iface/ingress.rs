//! The poll's ingress: each frame the device received, up the stack to
//! the set.

use super::{InterfaceOf, PollIngressSingleResult};
use crate::device::Device;
use crate::sockets::{SocketSet, TcpMemory, UdpMemory};
use crate::time::Instant;

impl<const R: usize, const MB: usize> InterfaceOf<R, MB> {
    /// Drains the device's received frames; whether there was one.
    #[inline]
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
        sockets: &mut SocketSet<TM, UM>,
    ) -> bool {
        let mut received = false;
        while let Some(frame) = device.receive(timestamp) {
            sockets.udp_tx_empty = false;
            if ACQUIRING {
                self.stack.deliver_frame(sockets, frame);
            } else if IS_IP {
                self.stack.deliver_frame_ip(sockets, frame);
            } else {
                self.stack.deliver_frame_eth(sockets, frame);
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
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        let acquiring = ACQUIRING && self.prepare_sockets_bootstrap(sockets);
        let Some(frame) = device.receive(timestamp) else {
            return PollIngressSingleResult::None;
        };
        let udp_before = sockets.udp.rx_total();
        sockets.arrived_changed = false;
        sockets.udp_tx_empty = false;
        if ACQUIRING {
            self.stack.set_acquiring4(acquiring);
            self.stack.deliver_frame(sockets, frame);
            self.stack.set_acquiring4(false);
        } else {
            self.stack.deliver_frame(sockets, frame);
        }
        device.release();
        let _ = self.pull_phase(sockets, false);
        let changed = sockets.arrived_changed
            | sockets.finish_poll(self.stack.last_now())
            | (sockets.udp.rx_total() != udp_before);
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
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        let _ = self.prepare_sockets_bootstrap(sockets);
        let _ = self.pull_phase(sockets, false);
        self.socket_ingress::<D, TM, UM, true>(timestamp, device, sockets)
    }

    /// Takes at most one frame the device received.
    pub fn poll_ingress_single<D: Device + ?Sized, TM: TcpMemory, UM: UdpMemory>(
        &mut self,
        timestamp: Instant,
        device: &mut D,
        sockets: &mut SocketSet<TM, UM>,
    ) -> PollIngressSingleResult {
        let eff_ts = self.advance_time(timestamp);
        if self.changed {
            self.routes_due();
        }
        if sockets.config_gen != self.stack.config_gen() {
            if sockets.has_ipv4_bootstrap() {
                return self.acquisition_ingress(eff_ts, device, sockets);
            }
            self.sync_sockets_slow(sockets);
        }
        let _ = self.pull_phase(sockets, false);
        self.socket_ingress::<D, TM, UM, false>(eff_ts, device, sockets)
    }
}
