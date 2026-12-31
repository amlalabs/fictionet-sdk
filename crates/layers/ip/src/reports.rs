//! The reports of multicast groups still to be sent: one for each group that
//! was joined or left (RFC 2236 section 3, RFC 3810 section 6.1). A report is
//! made when it leaves, from the addresses held then, so it needs no place
//! among the ICMP messages.

use fictionet_core::Address;
use fictionet_core::layer::Header;
use fictionet_interface_datagrams::length;
use fictionet_interface_packets::Frame;

use crate::icmp::same_hop;
use crate::multicast::{GROUPS, IGMP_PACKET_LEN, MLD_REPORT_PACKET_LEN, NO_GROUP4};
use crate::{igmp, mld};

/// The most groups of a family that are joined, or left with their report still
/// to be sent.
pub const REPORTED: usize = 2 * GROUPS;

/// What a report tells the routers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroupReport {
    /// The host joined this IPv4 group: an `IGMPv2` Membership Report.
    Join4(u32),
    /// The host left this IPv4 group: an `IGMPv2` Leave Group.
    Leave4(u32),
    /// The host joined this IPv6 group: an `MLDv2` Report.
    Join6(u128),
    /// The host left this IPv6 group: an `MLDv2` Report.
    Leave6(u128),
}

impl GroupReport {
    /// The group it is about.
    const fn group(self) -> Address {
        match self {
            Self::Join4(group) | Self::Leave4(group) => Address::v4(group),
            Self::Join6(group) | Self::Leave6(group) => Address::v6(group),
        }
    }

    /// Whether it tells that the host left an IPv4 group other than `group`.
    const fn leaves4_beside(self, group: u32) -> bool {
        match self {
            Self::Leave4(left) => left != group,
            _ => false,
        }
    }

    /// Whether it tells that the host left an IPv6 group other than `group`.
    const fn leaves6_beside(self, group: u128) -> bool {
        match self {
            Self::Leave6(left) => left != group,
            _ => false,
        }
    }

    /// The length and next hop of its packet.
    pub(crate) const fn header(self) -> Header<Frame<u32>> {
        let (len, next_hop) = match self {
            Self::Join4(group) => (IGMP_PACKET_LEN, Address::v4(group)),
            Self::Leave4(_) => (IGMP_PACKET_LEN, Address::v4(igmp::ALL_ROUTERS)),
            Self::Join6(_) | Self::Leave6(_) => {
                (MLD_REPORT_PACKET_LEN, Address::v6(mld::ALL_MLDV2_ROUTERS))
            }
        };
        Header {
            len,
            requested: Frame {
                next_hop,
                bytes: length(len),
                tos: 0,
            },
            least: 0,
        }
    }
}

/// The reports to send, in order: at most one about each group.
#[derive(Clone, Copy, Debug)]
pub struct GroupReports {
    /// The reports, first `len`. There is room for [`REPORTED`] of each family.
    pub reports: [GroupReport; 2 * REPORTED],
    /// How many.
    pub len: usize,
}

impl GroupReports {
    /// None to send.
    pub(crate) const NONE: Self = Self {
        reports: [GroupReport::Join4(NO_GROUP4); 2 * REPORTED],
        len: 0,
    };

    /// `report` goes last, and an earlier one about the same group does not go.
    #[cold]
    #[inline(never)]
    pub const fn add(&mut self, report: GroupReport) {
        let mut kept = 0;
        let mut at = 0;
        while at < self.len {
            let earlier = self.reports[at];
            if !same_hop(earlier.group(), report.group()) {
                self.reports[kept] = earlier;
                kept += 1;
            }
            at += 1;
        }
        if kept < self.reports.len() {
            self.reports[kept] = report;
            kept += 1;
        }
        self.len = kept;
    }

    /// The report that goes next.
    #[must_use]
    #[inline]
    pub const fn first(&self) -> Option<GroupReport> {
        if self.len == 0 {
            None
        } else {
            Some(self.reports[0])
        }
    }

    /// Drops the first report.
    #[cold]
    #[inline(never)]
    pub(crate) const fn drop_first(&mut self) {
        let mut at = 1;
        while at < self.len {
            self.reports[at - 1] = self.reports[at];
            at += 1;
        }
        self.len = self.len.saturating_sub(1);
    }

    /// How many IPv4 groups other than `group` the host left whose report is
    /// still to be sent.
    pub(crate) const fn left4(&self, group: u32) -> usize {
        let mut count = 0;
        let mut at = 0;
        while at < self.len {
            if self.reports[at].leaves4_beside(group) {
                count += 1;
            }
            at += 1;
        }
        count
    }

    /// As `left4`, of IPv6 groups.
    pub(crate) const fn left6(&self, group: u128) -> usize {
        let mut count = 0;
        let mut at = 0;
        while at < self.len {
            if self.reports[at].leaves6_beside(group) {
                count += 1;
            }
            at += 1;
        }
        count
    }
}
