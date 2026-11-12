//! What a device says it is, and the state it reports.
//!
//! Every protocol that identifies a device reads the same [`Identity`]:
//! Modbus device identification, the CIP identity object, an S7 module
//! identification list, an SNMP system group. Core fills none of it. A
//! world or a vendor profile in `fictionet-extras` sets the values, and a
//! default identity is empty.

/// A version number: firmware, hardware or a block's version.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Version {
    /// The major number.
    pub major: u8,
    /// The minor number.
    pub minor: u8,
    /// The patch or build number; zero where a protocol names only two.
    pub patch: u8,
}

/// What a device says it is.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Identity {
    /// The vendor's name.
    pub vendor: String,
    /// The vendor's web address.
    pub vendor_url: String,
    /// The product's name, such as a CPU family and model.
    pub product: String,
    /// The model or module type name.
    pub model: String,
    /// The vendor's order number or product code, as printed on the device.
    pub order_number: String,
    /// The serial number, as printed on the device.
    pub serial: String,
    /// The firmware version.
    pub firmware: Version,
    /// The hardware version.
    pub hardware: Version,
    /// The station or plant designation the owner configured.
    pub station: String,
    /// The module's name in the owner's configuration.
    pub module: String,
    /// Where the device is, as the owner configured it.
    pub location: String,
    /// The name of the application the device runs.
    pub application: String,
    /// The copyright notice the firmware reports.
    pub copyright: String,
    /// The objects Modbus read device identification answers with, as the
    /// profile sets them: vendors spell the revision and product code
    /// each their own way. `None` for a device without it, which answers
    /// illegal function.
    pub modbus: Option<fictionet::stdlib::protocols::modbus::Identification>,
}

/// The operating state a device reports, whatever its kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum State {
    /// Starting up: running its startup routine.
    Starting,
    /// Running normally.
    Running,
    /// Stopped: powered and reachable, its program or outputs halted.
    Stopped,
    /// Halted by a fault it found in itself.
    Faulted,
}

/// A device with an identity and a state, which identification views read.
pub trait Device: Send {
    /// What the device says it is.
    fn identity(&self) -> &Identity;
    /// The state it reports now.
    fn state(&self) -> State;
}
