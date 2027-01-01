use crate::{Data, Error, Imap, Operation, Response, proto};
use alloc::vec::Vec;
use proto::{ESearch, SequenceSet};

impl Imap {
    pub(super) fn search(&mut self, ids: &[u32], seq: Option<u64>) -> Result<(), Error> {
        let p = self.pending.as_ref().ok_or(Error::State)?;
        let Operation::Search { uid, .. } = p.op else {
            return Err(Error::State);
        };
        let results = p.search.as_ref().ok_or(Error::State)?;
        if (results.mod_seq && !ids.is_empty()) != seq.is_some() || seq == Some(0) {
            return Err(Error::State);
        }
        let mut last = 0;
        for &id in ids {
            if id <= last || (!uid && id > self.exists()) {
                return Err(Error::State);
            }
            last = id;
        }
        if self.enabled.rev2 || results.options.is_some() {
            let mut result = ESearch {
                tag: Some(p.tag.clone()),
                uid,
                mod_seq: seq,
                ..ESearch::default()
            };
            let options = results.options.as_deref().unwrap_or_default();
            let mut show = options.is_empty();
            if options.is_empty() {
                result.all = ranges(ids);
            }
            for name in options {
                match name.to_ascii_uppercase().as_str() {
                    "ALL" => result.all = ranges(ids),
                    "MIN" => result.min = ids.first().copied(),
                    "MAX" => result.max = ids.last().copied(),
                    "COUNT" => result.count = Some(ids.len() as u32),
                    "SAVE" => continue,
                    _ => return Err(Error::State),
                }
                show = true;
            }
            if show {
                self.write(&Response::Data(Data::ESearch(result)))?;
            }
        } else {
            self.write(&Response::Data(Data::Search(ids.to_vec(), seq)))?;
        }
        self.pending.as_mut().ok_or(Error::State)?.search = None;
        Ok(())
    }
}

fn ranges(ids: &[u32]) -> Option<SequenceSet> {
    let (&first, rest) = ids.split_first()?;
    let mut ranges = Vec::new();
    let mut start = first;
    let mut end = first;
    for &n in rest {
        if n - end > 1 {
            ranges.push((Some(start), Some(end)));
            start = n;
        }
        end = n;
    }
    ranges.push((Some(start), Some(end)));
    Some(SequenceSet::Ranges(ranges))
}
