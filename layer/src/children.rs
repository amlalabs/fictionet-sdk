//! [`Children`]: one layer for each child of a multiplexed port.

use std::collections::{BTreeMap, VecDeque};

use fictionet_world::time::Instant;

use crate::{Admit, ChildId, Env, Layer, Mux, MuxCommand, MuxEvent, Never, Port, Release, Top};

/// The top of a multiplexed carrier: one `C` for each child the peer
/// opens, such as a handler for each HTTP/2 stream.
///
/// `make` builds the layer of a new child. `most` is how many children
/// run at once, a number of the protocol's that the layer below also
/// tells its peer: a child opened past it is closed at once. A child whose
/// layer fails is closed, and the others go on.
pub struct Children<P: Port, C: Layer<Lower = P, Upper = Top>> {
    make: fn(ChildId) -> C,
    most: usize,
    children: BTreeMap<ChildId, C>,
    /// Closes to send down, ahead of the children's own commands.
    closes: VecDeque<ChildId>,
    /// The child whose commands are taken first in the next pass, so that
    /// one busy child does not hold back the rest.
    turn: Option<ChildId>,
}

impl<P: Port, C: Layer<Lower = P, Upper = Top>> Children<P, C> {
    /// Children made by `make`, at most `most` at once.
    pub fn new(make: fn(ChildId) -> C, most: usize) -> Children<P, C> {
        Children {
            make,
            most,
            children: BTreeMap::new(),
            closes: VecDeque::new(),
            turn: None,
        }
    }

    /// How many children run now.
    pub fn len(&self) -> usize {
        self.children.len()
    }

    /// Whether no child runs now.
    pub fn is_empty(&self) -> bool {
        self.children.is_empty()
    }

    /// Ends child `id` and tells the layer below.
    fn close(&mut self, env: &mut Env<'_>, id: ChildId) {
        if let Some(child) = self.children.remove(&id) {
            child.retire(env);
        }
        self.closes.push_back(id);
    }
}

impl<P: Port, C: Layer<Lower = P, Upper = Top>> Layer for Children<P, C> {
    type Lower = Mux<P>;
    type Upper = Top;
    type Work = (ChildId, C::Work);
    type Done = (ChildId, C::Done);
    type Error = Never;

    fn on_event(
        &mut self,
        env: &mut Env<'_>,
        event: MuxEvent<P>,
    ) -> Result<Admit<MuxEvent<P>>, Never> {
        match event {
            MuxEvent::Opened(id) => {
                if self.children.len() < self.most && !self.children.contains_key(&id) {
                    self.children.insert(id, (self.make)(id));
                } else {
                    self.closes.push_back(id);
                }
            }
            MuxEvent::Child(id, event) => {
                let Some(child) = self.children.get_mut(&id) else {
                    event.release(env);
                    return Ok(Admit::Taken);
                };
                match child.on_event(env, event) {
                    Ok(Admit::Taken) => {}
                    Ok(Admit::Blocked(event)) => {
                        return Ok(Admit::Blocked(MuxEvent::Child(id, event)));
                    }
                    Err(_) => self.close(env, id),
                }
            }
            MuxEvent::Closed(id) => {
                if let Some(child) = self.children.remove(&id) {
                    child.retire(env);
                }
            }
        }
        Ok(Admit::Taken)
    }

    fn on_command(&mut self, _: &mut Env<'_>, command: Never) -> Result<Admit<Never>, Never> {
        match command {}
    }

    fn take_command(&mut self, env: &mut Env<'_>) -> Option<MuxCommand<P>> {
        if let Some(id) = self.closes.pop_front() {
            return Some(MuxCommand::Close(id));
        }
        // From the child after the last one served, around to it.
        let first = self.turn;
        let after = self
            .children
            .range_mut(first.map_or(ChildId(0), |id| ChildId(id.0.wrapping_add(1)))..);
        let mut found = None;
        for (id, child) in after {
            if let Some(command) = child.take_command(env) {
                found = Some((*id, command));
                break;
            }
        }
        if found.is_none()
            && let Some(first) = first
        {
            for (id, child) in self.children.range_mut(..=first) {
                if let Some(command) = child.take_command(env) {
                    found = Some((*id, command));
                    break;
                }
            }
        }
        let (id, command) = found?;
        self.turn = Some(id);
        Some(MuxCommand::Child(id, command))
    }

    fn take_event(&mut self, _: &mut Env<'_>) -> Option<Never> {
        None
    }

    fn deadline(&self) -> Option<Instant> {
        self.children.values().filter_map(C::deadline).min()
    }

    fn on_time(&mut self, env: &mut Env<'_>) -> Result<(), Never> {
        let now = env.now();
        let mut failed = Vec::new();
        for (id, child) in &mut self.children {
            if child.deadline().is_some_and(|at| at <= now) && child.on_time(env).is_err() {
                failed.push(*id);
            }
        }
        for id in failed {
            self.close(env, id);
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_>) -> Result<bool, Never> {
        let mut moved = false;
        let mut failed = Vec::new();
        for (id, child) in &mut self.children {
            match child.advance(env) {
                Ok(child_moved) => moved |= child_moved,
                Err(_) => failed.push(*id),
            }
        }
        for id in failed {
            self.close(env, id);
            moved = true;
        }
        Ok(moved)
    }

    fn take_work(&mut self) -> Option<(ChildId, C::Work)> {
        self.children
            .iter_mut()
            .find_map(|(id, child)| child.take_work().map(|work| (*id, work)))
    }

    fn on_done(&mut self, env: &mut Env<'_>, (id, done): (ChildId, C::Done)) -> Result<(), Never> {
        if let Some(child) = self.children.get_mut(&id)
            && child.on_done(env, done).is_err()
        {
            self.close(env, id);
        }
        Ok(())
    }

    fn retire(self, env: &mut Env<'_>) {
        for child in self.children.into_values() {
            child.retire(env);
        }
    }
}
