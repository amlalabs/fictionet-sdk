import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Lemmas.Queue

/-! # A queued datagram whose source check is out of date

`send_written` queues the source check `send_room` made. If a native recheck took the
address away in between, the entry says `.Held` of a source the host does not hold.
Nothing here excludes such an entry: `UdpHeldEntry` is what every entry marked `.Held`
says of itself, and `UdpLateEntry` adds that the native check answers otherwise now. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- The native source check of `source` against the host fields `u` keeps. -/
abbrev udpCheckNow (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr)
    (source : addresses.Address) : Result SourceCheck :=
  check mem.AddressListInst u.source4 u.source6 u.addresses source

/-- The entry is marked `.Held`, of an address of its remote's family: one the caller
named, or zero for the interface's own. -/
structure UdpHeldEntry (m : Meta) : Prop where
  entry : ∃ port tos hop df, m.entry = .Outbound port .Held tos hop df
  family : same_family m.local m.remote = ok true

/-- It is marked `.Held`, and the native check does not answer that for `u`. -/
structure UdpLateEntry (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) (m : Meta) : Prop
    extends UdpHeldEntry m where
  gone : udpCheckNow mem u m.local = ok .Unchecked

/-- The table `u` holds the entry `m` at place `k` of row `i`'s send queue. -/
def UdpQueuedAt (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) (i : Usize) (k : Nat)
    (m : Meta) : Prop :=
  ∃ row es met pay, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
    es[k]? = some m

/-- No queued entry of `u` is late. -/
def UdpNoLate (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) : Prop :=
  ∀ i k m, UdpQueuedAt mem u i k m → ¬ UdpLateEntry mem u m

/-- What the check of an entry from `source` says once the native check answered `now`:
`.Held` when the host has it. If not, a source the caller named is `.Withdrawn` and the
interface's own is `.Unchecked`. -/
def udpCheckAfter (source : addresses.Address) (now : SourceCheck) : SourceCheck :=
  match now with
  | .Held => .Held
  | _ => if namedSource source then .Withdrawn else .Unchecked

theorem udpCheckAfter_eq (source : addresses.Address) (s4 : U32) (s6 : U128) (a : AddressLists) :
    recheckOf source .Held (checkOf s4 s6 a source) = udpCheckAfter source (checkOf s4 s6 a source) := by
  unfold checkOf; split <;> rfl

/-- What a native recheck at the host `u'` writes in an entry marked `.Held`, late or
not. It is an ordinary check again. -/
theorem UdpHeldEntry.recheck {mem : memory.Memory UM U P Rows Addr} {u' : Udp UM U P Rows Addr} {m m' : Meta}
    {a : AddressLists} (held : UdpHeldEntry m) (reads : ReadsAs mem.AddressListInst u'.addresses a)
    (checked : QueueRechecked u'.source4 u'.source6 a m m') :
    ∃ now port tos hop df, udpCheckNow mem u' m.local = ok now ∧ m.entry = .Outbound port .Held tos hop df ∧
      m' = { m with entry := .Outbound port (udpCheckAfter m.local now) tos hop df } ∧
      ¬ UdpLateEntry mem u' m' := by
  obtain ⟨port, tos, hop, df, entry⟩ := held.entry
  obtain ⟨rest, checked⟩ := checked
  rw [entry] at checked
  obtain ⟨now, written, is_⟩ := checked
  have answer := check_eq reads u'.source4 u'.source6 m.local
  rw [← is_ held.family, udpCheckAfter_eq] at written
  refine ⟨_, port, tos, hop, df, answer, entry, by rw [rest, written], fun late => ?_⟩
  obtain ⟨_, _, _, _, marked⟩ := late.entry
  have gone := late.gone
  rw [written] at marked
  rw [rest] at gone
  unfold udpCheckNow at gone
  rw [check_eq reads] at gone
  rw [Library.ok_inj gone] at marked
  injection marked with _ marked
  unfold udpCheckAfter at marked
  dsimp only at marked
  split at marked <;> cases marked

end StackGlue.Poll
