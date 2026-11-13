use alloc::boxed::Box;
use alloc::vec::Vec;
use core::mem;

use fictionet_buf::Fork;
use pki_types::UnixTime;

use crate::crypto::SecureRandom;
use crate::server::ProducesTickets;
use crate::{rand, Error};

type Generator =
    fn(&mut dyn SecureRandom) -> Result<Box<dyn ProducesTickets>, rand::GetRandomFailed>;

/// A ticketer with a current key, a previous key, and a prepared replacement.
#[derive(Debug)]
pub struct TicketSwitcher {
    pub(crate) generator: Generator,
    lifetime: u32,
    next: Option<Box<dyn ProducesTickets>>,
    current: Box<dyn ProducesTickets>,
    previous: Option<Box<dyn ProducesTickets>>,
    next_switch_time: u64,
}

impl Fork for TicketSwitcher {
    fn fork(&self) -> Self {
        Self {
            generator: self.generator,
            lifetime: self.lifetime,
            next: self.next.as_ref().map(|ticket| ticket.fork()),
            current: self.current.fork(),
            previous: self.previous.as_ref().map(|ticket| ticket.fork()),
            next_switch_time: self.next_switch_time,
        }
    }
}

impl TicketSwitcher {
    /// Create keys that rotate every `lifetime` seconds using the supplied random source and time.
    #[deprecated(note = "use TicketRotator instead")]
    pub fn new(
        lifetime: u32,
        generator: Generator,
        random: &mut dyn SecureRandom,
        now: UnixTime,
    ) -> Result<Self, Error> {
        Ok(Self {
            generator,
            lifetime,
            next: Some(generator(random)?),
            current: generator(random)?,
            previous: None,
            next_switch_time: now.as_secs().saturating_add(u64::from(lifetime)),
        })
    }

    pub(crate) fn maybe_roll(
        &mut self,
        now: UnixTime,
        random: &mut dyn SecureRandom,
    ) -> Option<()> {
        let now = now.as_secs();
        if now <= self.next_switch_time {
            return Some(());
        }
        if let Some(next) = self.next.take() {
            self.previous = Some(mem::replace(&mut self.current, next));
            self.next_switch_time = now.saturating_add(u64::from(self.lifetime));
            self.next = Some((self.generator)(random).ok()?);
        } else {
            let next = (self.generator)(random).ok()?;
            let current = (self.generator)(random).ok()?;
            self.next = Some(next);
            self.previous = Some(mem::replace(&mut self.current, current));
            self.next_switch_time = now.saturating_add(u64::from(self.lifetime));
        }
        Some(())
    }
}

impl ProducesTickets for TicketSwitcher {
    fn fork(&self) -> Box<dyn ProducesTickets> {
        Box::new(Fork::fork(self))
    }
    fn lifetime(&self) -> u32 {
        self.lifetime * 2
    }
    fn enabled(&self) -> bool {
        true
    }
    fn sealed_len(&self, plain: usize) -> usize {
        self.current.sealed_len(plain)
    }
    fn encrypt(
        &mut self,
        message: &[u8],
        random: &mut dyn SecureRandom,
        now: UnixTime,
    ) -> Option<Vec<u8>> {
        self.maybe_roll(now, random)?;
        self.current.encrypt(message, random, now)
    }
    fn decrypt(
        &mut self,
        ciphertext: &[u8],
        random: &mut dyn SecureRandom,
        now: UnixTime,
    ) -> Option<Vec<u8>> {
        self.maybe_roll(now, random)?;
        self.current.decrypt(ciphertext, random, now).or_else(|| {
            self.previous
                .as_mut()
                .and_then(|previous| previous.decrypt(ciphertext, random, now))
        })
    }
}

/// A ticketer that replaces its current key periodically and retains the previous key.
#[derive(Debug)]
pub struct TicketRotator {
    pub(crate) generator: Generator,
    lifetime: u32,
    current: Box<dyn ProducesTickets>,
    previous: Option<Box<dyn ProducesTickets>>,
    next_switch_time: u64,
}

impl Fork for TicketRotator {
    fn fork(&self) -> Self {
        Self {
            generator: self.generator,
            lifetime: self.lifetime,
            current: self.current.fork(),
            previous: self.previous.as_ref().map(|ticket| ticket.fork()),
            next_switch_time: self.next_switch_time,
        }
    }
}

impl TicketRotator {
    /// Create a ticketer that rotates every `lifetime` seconds using the supplied random source and time.
    pub fn new(
        lifetime: u32,
        generator: Generator,
        random: &mut dyn SecureRandom,
        now: UnixTime,
    ) -> Result<Self, Error> {
        Ok(Self {
            generator,
            lifetime,
            current: generator(random)?,
            previous: None,
            next_switch_time: now.as_secs().saturating_add(u64::from(lifetime)),
        })
    }

    pub(crate) fn maybe_roll(
        &mut self,
        now: UnixTime,
        random: &mut dyn SecureRandom,
    ) -> Option<()> {
        let now = now.as_secs();
        if now > self.next_switch_time {
            let next = (self.generator)(random).ok()?;
            self.previous = Some(mem::replace(&mut self.current, next));
            self.next_switch_time = now.saturating_add(u64::from(self.lifetime));
        }
        Some(())
    }
}

impl ProducesTickets for TicketRotator {
    fn fork(&self) -> Box<dyn ProducesTickets> {
        Box::new(Fork::fork(self))
    }
    fn lifetime(&self) -> u32 {
        self.lifetime * 2
    }
    fn enabled(&self) -> bool {
        true
    }
    fn sealed_len(&self, plain: usize) -> usize {
        self.current.sealed_len(plain)
    }
    fn encrypt(
        &mut self,
        message: &[u8],
        random: &mut dyn SecureRandom,
        now: UnixTime,
    ) -> Option<Vec<u8>> {
        self.maybe_roll(now, random)?;
        self.current.encrypt(message, random, now)
    }
    fn decrypt(
        &mut self,
        ciphertext: &[u8],
        random: &mut dyn SecureRandom,
        now: UnixTime,
    ) -> Option<Vec<u8>> {
        self.maybe_roll(now, random)?;
        self.current.decrypt(ciphertext, random, now).or_else(|| {
            self.previous
                .as_mut()
                .and_then(|previous| previous.decrypt(ciphertext, random, now))
        })
    }
}
