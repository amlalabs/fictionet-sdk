//! The engine as one machine of a stack (`fictionet_core::Stack`): IP below,
//! the applications above. From below it takes IP's datagrams and ICMP
//! errors; it gives IP its sends, delivery advice and one verdict for each
//! datagram it took (a Port Unreachable request or a release). From above it
//! takes commands; it gives up each command's answer and each binding's
//! deliveries, with the binding they are for.

use fictionet_core::{Down, Holds, Room, SM, Source, Time, Up, Wake};

use crate::{Answer, Binding, Command, Delivery, Ip, IpInput, IpOutput, Request, Udp, Verdict};

/// What the engine gives the applications.
pub enum HostUp<B> {
    /// The answer to the last command.
    Answer(Answer),
    /// A binding's oldest unread delivery.
    Delivery {
        /// The binding the delivery is for.
        binding: Binding,
        /// The delivery.
        delivery: Delivery<B>,
    },
}

impl<P, B, const N: usize, const M: usize> Udp<P, B, N, M> {
    /// A row that holds an unread delivery: the first from `next_row` on,
    /// else the first from the first row.
    const fn waiting(&self) -> Option<usize> {
        match self.first_from(self.next_row) {
            Some(at) => Some(at),
            None => self.first_from(0),
        }
    }

    /// The first row at or after `at` that holds an unread delivery.
    const fn first_from(&self, start: usize) -> Option<usize> {
        let mut at = start;
        while at < N {
            if !self.inboxes[at].is_empty() {
                return Some(at);
            }
            at += 1;
        }
        None
    }
}

/// From below: datagrams and ICMP errors from IP, in order, while no verdict
/// waits and no binding's reports are full. Each datagram leaves a verdict,
/// so a step takes at most one datagram, after ICMP errors until a binding's
/// reports fill. What the engine cannot keep it drops and counts.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> SM<Up<IpInput<B>>> for Udp<P, B, N, M> {
    fn step<I: Source<Up<IpInput<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut took = false;
        while self.ip_room() {
            match inputs.next() {
                Some(Up(input)) => {
                    self.ip_input(input);
                    took = true;
                }
                None => break,
            }
        }
        if took { Some(now) } else { None }
    }
}

/// From above: commands, one at a time. A command is taken only when no
/// command and no answer waits.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> SM<Down<Command<B>>>
    for Udp<P, B, N, M>
{
    fn step<I: Source<Down<Command<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if !self.user_room() {
            return None;
        }
        match inputs.next() {
            Some(Down(command)) => {
                self.command(command);
                Some(now)
            }
            None => None,
        }
    }
}

/// Upward: the answer to the last command first, then the oldest delivery
/// of one binding. The bindings take turns: the search starts at the row
/// after the one that gave last.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Source<Up<HostUp<B>>>
    for Udp<P, B, N, M>
{
    fn next(&mut self) -> Option<Up<HostUp<B>>> {
        if let Some(answer) = self.answer() {
            return Some(Up(HostUp::Answer(answer)));
        }
        let Some(at) = self.waiting() else {
            return None;
        };
        let Some(binding) = self.bindings.binding(at) else {
            return None;
        };
        let binding = *binding;
        let Some(delivery) = self.take(at) else {
            return None;
        };
        self.next_row = at + 1;
        Some(Up(HostUp::Delivery { binding, delivery }))
    }
}

/// Downward: what goes to IP. A waiting request and a verdict take turns,
/// so neither starves the other.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Source<Down<IpOutput<B>>>
    for Udp<P, B, N, M>
{
    fn next(&mut self) -> Option<Down<IpOutput<B>>> {
        let verdict_first = self.verdict_turn | self.pending.is_none();
        if verdict_first && let Some(v) = self.verdict.take() {
            self.verdict_turn = false;
            return match v {
                Verdict::PortUnreachable(p) => Some(Down(IpOutput::PortUnreachable(p))),
                Verdict::Release => Some(Down(IpOutput::Release)),
            };
        }
        match self.pending.take() {
            Some(Request::Send(o)) => {
                self.verdict_turn = true;
                Some(Down(IpOutput::Send(o)))
            }
            Some(Request::Advise(a)) => {
                self.verdict_turn = true;
                Some(Down(IpOutput::Advise(a)))
            }
            None => None,
        }
    }
}

/// Room from below: no verdict waits and no binding's reports are full.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Room<Up<IpInput<B>>>
    for Udp<P, B, N, M>
{
    fn room(&self) -> bool {
        self.ip_room()
    }
}

/// Room from above: no command and no answer waits.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Room<Down<Command<B>>>
    for Udp<P, B, N, M>
{
    fn room(&self) -> bool {
        self.user_room()
    }
}

impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Holds<Up<HostUp<B>>>
    for Udp<P, B, N, M>
{
    fn holds(&self) -> bool {
        if self.answer.is_some() {
            return true;
        }
        self.waiting().is_some()
    }
}

impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Holds<Down<IpOutput<B>>>
    for Udp<P, B, N, M>
{
    fn holds(&self) -> bool {
        if self.verdict.is_some() {
            return true;
        }
        self.pending.is_some()
    }
}

/// UDP keeps no timer: a step does something only on an input.
impl<P: Ip, B: AsRef<[u8]>, const N: usize, const M: usize> Wake for Udp<P, B, N, M> {
    fn wake(&self) -> Option<Time> {
        None
    }
}
