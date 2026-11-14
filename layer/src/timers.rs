//! [`Timetable`]: a layer's timers, as plain data.

use fictionet_world::time::Instant;

/// The timers of one layer: at most one deadline for each timer `T` the
/// layer names, usually an enum. A layer keeps one as a field, answers
/// [`Layer::deadline`](crate::Layer::deadline) with [`next`](Self::next),
/// and takes each timer that is [`due`](Self::due) in
/// [`Layer::on_time`](crate::Layer::on_time).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Timetable<T> {
    /// Each armed timer and when it is due. A layer names a handful, so a
    /// scan finds the first.
    armed: Vec<(T, Instant)>,
}

impl<T> Default for Timetable<T> {
    fn default() -> Timetable<T> {
        Timetable { armed: Vec::new() }
    }
}

impl<T: Copy + Eq> Timetable<T> {
    /// Arms `timer` for `at`, in place of the time it was armed for.
    pub fn set(&mut self, timer: T, at: Instant) {
        match self.armed.iter_mut().find(|(armed, _)| *armed == timer) {
            Some(entry) => entry.1 = at,
            None => self.armed.push((timer, at)),
        }
    }

    /// Disarms `timer`.
    pub fn cancel(&mut self, timer: T) {
        self.armed.retain(|(armed, _)| *armed != timer);
    }

    /// When `timer` is due, if it is armed.
    pub fn armed(&self, timer: T) -> Option<Instant> {
        self.armed
            .iter()
            .find(|(armed, _)| *armed == timer)
            .map(|(_, at)| *at)
    }

    /// When the first timer is due, if any is armed.
    pub fn next(&self) -> Option<Instant> {
        self.armed.iter().map(|(_, at)| *at).min()
    }

    /// Takes the timer due first among those due at `now` or before, the
    /// one armed earliest among equals, and disarms it.
    pub fn due(&mut self, now: Instant) -> Option<T> {
        let mut first: Option<usize> = None;
        for (index, (_, at)) in self.armed.iter().enumerate() {
            if *at <= now && first.is_none_or(|first| *at < self.armed[first].1) {
                first = Some(index);
            }
        }
        first.map(|index| self.armed.remove(index).0)
    }
}
