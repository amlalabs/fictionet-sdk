import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # The source checks of the UDP table, read from the native fields alone

`PublicSourceState.checks` and the phases of its entries speak of the host at the
run's configuration. `UdpTableChecksNative` says the same of the fields native
`check` reads: the two interface addresses and the address list the UDP layer
holds. A native step that leaves those fields and each row's own checks keeps it
(`UdpTableChecksNative.kept`), whatever it does to the queues.

`UdpSourceNative` is what the check of one queued entry says of those fields. It
asks the native check, so it has a reading with `any_ip` too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- What native UDP reads to check a source. -/
structure UdpSourceHost (Addr : Type) where
  source4 : U32
  source6 : U128
  addresses : Addr

section Checks

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsCk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

def udpSourceHost (u : UdpState) : UdpSourceHost Addr := ⟨u.source4, u.source6, u.addresses⟩

/-- Native `check` of `source` answers `sc`. -/
def UdpSourceHost.Answers (host : UdpSourceHost Addr) (inst : memory.AddressList Addr)
    (source : addresses.Address) (sc : SourceCheck) : Prop :=
  check inst host.source4 host.source6 host.addresses source = ok sc

/-- `UdpRowCheckTrue`, of the native fields. -/
def UdpRowCheckNative (inst : memory.AddressList Addr) (host : UdpSourceHost Addr)
    (local_ : addresses.Address) (sc : SourceCheck) : Prop :=
  sc = .Unchecked ∨ sc = .Held ∧ host.Answers inst local_ .Held

/-- `UdpRowChecksTrue`, of the native fields. -/
def UdpRowChecksNative (inst : memory.AddressList Addr) (host : UdpSourceHost Addr) (sock : Socket U P) : Prop :=
  match sock.address with
  | none => UdpRowCheckNative inst host (coldWildcardZeroAddr .v4) sock.checked4 ∧
      UdpRowCheckNative inst host (coldWildcardZeroAddr .v6) sock.checked6
  | some (.V4 a) => UdpRowCheckNative inst host (.V4 a) sock.checked4 ∧ sock.checked6 = .Unchecked
  | some (.V6 a) => sock.checked4 = .Unchecked ∧ UdpRowCheckNative inst host (.V6 a) sock.checked6

def UdpTableChecksNative (mem : memory.Memory UM U P Rows Addr) (u : UdpState) : Prop :=
  ∀ i sock, (uRowsCk mem).row u.rows i = ok (some sock) →
    UdpRowChecksNative mem.AddressListInst (udpSourceHost u) sock ∧
      (sock.bootstrap = .Acquiring → u.bootstrap.mode = .Acquiring)

theorem udpTableChecks_native_iff {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u : UdpState}
    (config : SimConfig mem c u.source4 u.source6 u.size4_max u.size6_max u.addresses u.send_error
      u.send_error_at) (mode : u.bootstrap.mode = c.boot) : UdpTableChecksTrue mem c u ↔ UdpTableChecksNative mem u := by
  have one : ∀ a sc, UdpRowCheckTrue c a sc ↔ UdpRowCheckNative mem.AddressListInst (udpSourceHost u) a sc := by
    intro a sc
    unfold UdpRowCheckTrue UdpRowCheckNative UdpSourceHost.Answers udpSourceHost
    rw [UdpEffect.check_eq config.addresses, config.source4, config.source6, Result.ok.injEq]
  have row : ∀ sock : Socket U P, UdpRowChecksTrue c sock ↔
      UdpRowChecksNative mem.AddressListInst (udpSourceHost u) sock ∧
        (sock.bootstrap = .Acquiring → u.bootstrap.mode = .Acquiring) := by
    intro sock
    unfold UdpRowChecksTrue UdpRowChecksNative
    rw [mode, and_comm]
    rcases sock.address with _ | (_ | _) <;> simp only [one]
  unfold UdpTableChecksTrue UdpTableChecksNative
  simp only [row]

/-- From `u` to `u'` the host fields are the same, and each row has the address, the
checks and the permission the row at its index had. -/
structure UdpRowChecksKept (mem : memory.Memory UM U P Rows Addr) (u u' : UdpState) : Prop where
  host : udpSourceHost u' = udpSourceHost u
  mode : u'.bootstrap = u.bootstrap
  row : ∀ i sock', (uRowsCk mem).row u'.rows i = ok (some sock') → ∃ sock,
    (uRowsCk mem).row u.rows i = ok (some sock) ∧ sock'.address = sock.address ∧
      sock'.checked4 = sock.checked4 ∧ sock'.checked6 = sock.checked6 ∧ sock'.bootstrap = sock.bootstrap

theorem UdpTableChecksNative.kept {mem : memory.Memory UM U P Rows Addr} {u u' : UdpState}
    (checks : UdpTableChecksNative mem u) (same_ : UdpRowChecksKept mem u u') : UdpTableChecksNative mem u' := by
  intro i sock' read
  obtain ⟨sock, before, address, four, six, boot⟩ := same_.row i sock' read
  obtain ⟨old, allowed⟩ := checks i sock before
  refine ⟨?_, by rw [same_.mode, boot]; exact allowed⟩
  unfold UdpRowChecksNative at old ⊢
  rw [same_.host, address, four, six]
  exact old

end Checks

/-- The check a queued entry carries, when it says something of the host now. A wildcard
whose report is owed has left its queue. A datagram from 0.0.0.0 and a late one carry a
check that says nothing of the host. -/
def PublicSourceEntry.check? : PublicSourceEntry → Option SourceCheck
  | .wildcard t => t.phase.queuedCheck
  | .named t => some t.check
  | .bootstrap _ | .late .. => none

/-- What the check a queued entry carries says of the native host fields. -/
def UdpSourceNative {Addr : Type} (inst : memory.AddressList Addr) (host : UdpSourceHost Addr) :
    PublicSourceOccurrence → SourceCheck → Prop
  | _, .Unchecked => True
  | .wildcard occ, .Held => host.Answers inst (coldWildcardZeroAddr occ.family) .Held
  | .named occ, .Held => host.Answers inst occ.source .Held
  | .named occ, .Withdrawn => host.Answers inst occ.source .Unchecked
  | _, _ => False

/-- The phase of an entry gives the native reading of its check. -/
theorem PublicSourceEntry.QueuedPhase.native {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {u : Udp UM U P Rows Addr}
    (config : SimConfig mem c u.source4 u.source6 u.size4_max u.size6_max u.addresses u.send_error
      u.send_error_at) {e : PublicSourceEntry} (phase : e.QueuedPhase c u.chosen u.send_error) :
    ∀ sc, e.check? = some sc → UdpSourceNative mem.AddressListInst (udpSourceHost u) e.occ sc := by
  intro sc carried
  have answers : ∀ a, UdpEffect.checkOf c.s4 c.s6 c.addrs a = .Held →
      (udpSourceHost u).Answers mem.AddressListInst a .Held := fun a held => by
    unfold UdpSourceHost.Answers udpSourceHost
    rw [UdpEffect.check_eq config.addresses, config.source4, config.source6, held]
  cases e with
  | wildcard t =>
    obtain ⟨occ, pos, queued⟩ := t
    have held : coldWildcardFallbackOk occ.family c.s4 c.s6 = true →
        (udpSourceHost u).Answers mem.AddressListInst (coldWildcardZeroAddr occ.family) .Held := fun ok_ =>
      answers _ (by rw [coldWildcard_checkOf_eq, ok_]; rfl)
    cases queued with
    | unchecked => cases carried; trivial
    | syncedHeld => cases carried; exact held phase
    | prepared _ => cases carried; exact held phase.2.2.2.1
    | pendingUnsentRefusal _ => cases carried
  | named t =>
    obtain ⟨occ, pos, queued⟩ := t
    cases carried
    cases queued with
    | Unchecked => trivial
    | Held => exact answers _ ((checkOf_held_iff_mem_hostAddressesOf config.cfg_ok occ.nonzero).mpr phase)
    | Withdrawn =>
      change check _ u.source4 u.source6 u.addresses occ.source = ok .Unchecked
      rw [UdpEffect.check_eq config.addresses, config.source4, config.source6,
        (checkOf_unchecked_iff_not_mem_hostAddressesOf config.cfg_ok occ.nonzero).mpr phase]
    | Unspecified | Revoked => exact phase.elim
  | bootstrap _ | late _ _ => cases carried

#print axioms udpTableChecks_native_iff
#print axioms UdpTableChecksNative.kept
#print axioms PublicSourceEntry.QueuedPhase.native

end StackGlue.Poll
