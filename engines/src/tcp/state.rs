#[derive(Clone, Copy, Default)]
pub(super) struct Credit {
    pub write: usize,
    pub read: usize,
    pub established: bool,
}

impl Credit {
    pub fn establish(&mut self, synchronized: bool) -> bool {
        let first = synchronized && !self.established;
        self.established = self.established || synchronized;
        first
    }

    pub fn grant(&mut self, room: usize) -> usize {
        let more = room.saturating_sub(self.write);
        self.write = self.write.saturating_add(more);
        more
    }

    pub fn write(&mut self, count: usize) -> bool {
        match self.write.checked_sub(count) {
            Some(left) => {
                self.write = left;
                true
            }
            None => false,
        }
    }

    pub fn read(&mut self, count: usize) -> bool {
        match self.read.checked_sub(count) {
            Some(left) => {
                self.read = left;
                true
            }
            None => false,
        }
    }

    pub fn receive(&mut self, more: usize) {
        self.read = self.read.saturating_add(more);
    }
}
