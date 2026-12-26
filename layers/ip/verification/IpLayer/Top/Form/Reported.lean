import RfcFormIpHost

/-! The IPv6 table of the host after a report of the link: which configured addresses are unique
and which deprecated, the router the link names, and which addresses the host holds. -/

open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The IPv6 side of the host as it is made: its table, and how many addresses it has places for,
the limit the user gives (`Limits::addresses6`; `Ip::new` refuses a shorter arena). `slots` is the
other limit the rules read: how many datagrams of either family the host reassembles at once
(`Limits::slots`). -/
structure StartSix where
  table : Whole.Six
  places : Nat
  slots : Nat

/-- The table with what the link's report `ev` says. Of an address (`Whole.Six.report`): "Once an
address is determined to be unique, it may be assigned to an interface" (RFC 4862 5.4), a duplicate
"MUST NOT be assigned to an interface" (5.4.5), and "A preferred address becomes deprecated when its
preferred lifetime expires" (5.5.4). Of the router: the one the report names, whichever the link
chose. -/
def sixAfterReport (six : Whole.Six) : Whole.Ev → Whole.Six
  | .linkAddress report => six.report report
  | .linkMtu link => { six with router := link.router }
  | _ => six

/-- The report `ev` changes the table `six` to `six'`: what it says, with the host holding the
addresses reported unique, as many as it has `places` for. No RFC text says which when there are
more: the host takes the preferred ones first, then the deprecated ones, each in the order
configured (native `Host::hold6`, and the check of the places in `Host::add6`). When it has places
for all of them it holds them all, as in `Whole.Reconfigured`. The tables are those of valid
addresses: `Host::add6` never holds one no host may have, such as `::1`. -/
def SixAfterReport (places : Nat) (six : Whole.Six) (ev : Whole.Ev) (six' : Whole.Six) : Prop :=
  sixAfterReport six ev ≠ six ∧
    six' = { sixAfterReport six ev with held := (sixAfterReport six ev).assigned.take places }

end IpLayerTop
