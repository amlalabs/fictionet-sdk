import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Accept.UdpSendRefused

/-! # A datagram a UDP send queued is the one the program asked for

From the ends the native code found and the source it let go: the slot and the port of the socket, the source named or
bound, one the host has, the length an IP datagram takes, and the permission where it goes from 0.0.0.0
(`queuedAs_of_ends`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerRfc (toAddress)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r r' : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {row : Socket p.U p.P}
  {to_ : sockets.udp.UdpTo} {len : Usize} {loc : addresses.Address} {check : SourceCheck}

private theorem source_held {R MB : Usize} {st : stackOn! lm R MB} (holds : udpStackHolds st loc = true) :
    (toAddress loc).zero = false ∧ Stack.holds_source lm.mem st loc = ok true := by
  unfold udpStackHolds at holds
  cases run : Stack.holds_source lm.mem st loc using Result.cases <;> simp_all

/-- The source the text asks for is the one the call or the socket names, unless the send leaves it to the host. -/
private theorem asksSource_eq (family : ∀ a, to_.local = some a → isV6 a = isV6 to_.remote.address)
    (address : row.address = g.bound handle) (permitted : g.permitted handle = true ↔ row.bootstrap = .Acquiring) :
    g.asksSource handle to_ =
      if udpSourceLeft row.address row.bootstrap to_ then none else (udpNamed to_).or row.address := by
  obtain ⟨⟨remote, port⟩, source⟩ := to_
  unfold Program.asksSource udpSourceLeft
  rw [← address]
  rcases source with _ | a
  · cases row.address <;> simp [udpNamed]
  · have same := family a rfl
    cases a <;> cases remote <;> cases same
    · cases boot : row.bootstrap <;> simp_all [udpNamed, valueOf, isV6, UScalar.eq_equiv]
    · rename_i a _
      by_cases zero : core.num.U128.from_be_bytes a = 0#u128 <;> rw [UScalar.eq_equiv] at zero <;>
        cases row.address <;> simp_all [udpNamed, valueOf, isV6, UScalar.eq_equiv]

theorem queuedAs_of_ends (stands : StandsWith o s n before m g r)
    (valid : AddressesHeld before.ifaceState.cx) (minted : handle.tag ≠ 0#u64)
    (log : r'.ipLog = m.ipLog) (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (found : udpSendEnds p.udp before.sockets.udp before.ifaceState.stack entry.df_mode row to_ len =
      ok (.Ok (loc, check)))
    (goes : udpSourceRefused before.ifaceState.stack row.bootstrap to_.remote.address (loc, check) = ok false)
    {octets : List U8} (length : octets.length = len.val) :
    QueuedAs s r' (datagramOf ⟨slot, to_, row.port, octets, entry.hop_limit, entry.df_mode, loc, check⟩) g
      before.ifaceState.cx.addressing handle octets to_ := by
  obtain ⟨_, _, _, state⟩ := stands.reached.udp.carrier.rows
  have found := udpSendEnds_taken found
  have ends := udpSendEnds_of_run (state.checks slot row read) state.sources found
  have address := (udp_row_names stands minted selected.selected read).1
  have named := udpNamed_of_selected minted selected
  have options := (stands.program.udp handle entry named).options
  have mine := (stands.program.udps handle).mpr ⟨_, named⟩
  have permitted : g.permitted handle = true ↔ row.bootstrap = .Acquiring :=
    ⟨fun has => by
      obtain ⟨_, _, again, -, boot⟩ := stands.permitted handle mine has slot selected.row
      cases Library.ok_inj (read.symm.trans again)
      exact boot,
      fun boot => stands.permits handle mine slot selected.row row.port ⟨row, read, rfl, boot⟩⟩
  obtain ⟨-, -, family, fits, _, sourced, from_⟩ := udpSplitEnds_source found
  have asked (a) (names : to_.local = some a) : isV6 a = isV6 to_.remote.address := by
    rcases sourced.named_family names with same | ⟨-, same⟩
    · exact sameFamily_iff.mp same
    · cases from_ with
      | inCall is => obtain rfl := Option.some.inj (same.symm.trans is); exact sameFamily_iff.mp family
      | bound none_ | wildcard none_ => cases same.symm.trans none_
  have asks := asksSource_eq (g := g) (handle := handle) asked address permitted
  refine
    { port := udp_row_port stands minted selected read ends.srcPort
      dest := rfl
      data := rfl
      source := ?_
      family := asked
      chosen := ?_
      held := ?_
      remote := ⟨?_, ends.dstPort, sameFamily_iff.mp family⟩
      long := ?_
      permitted := ?_
      hop := by rw [options]; rfl
      df := by rw [options]; rfl }
  · intro a is
    change loc = a
    rw [asks] at is
    cases sourced with
    | named own =>
      rw [own] at is
      cases from_ with
      | inCall names => simpa [show udpNamed to_ = _ from names] using is
      | bound none_ at_ => simpa [show udpNamed to_ = _ from none_, at_] using is
      | wildcard none_ at_ => simp [show udpNamed to_ = _ from none_, at_] at is
    | nothing left | chosen left => simp [left] at is
  · intro _ is
    change SourceFor s r' _ _ (some loc)
    rw [asks] at is
    cases sourced with
    | named own =>
      obtain ⟨none_, free⟩ : udpNamed to_ = none ∧ row.address = none := by simpa [own] using is
      simp [udpSourceLeft, none_, free] at own
    | chosen _ picked =>
      cases from_ with
      | inCall names =>
        obtain rfl := Option.some.inj names
        exact sourceFor_of_picked stands.reached valid stands.holds.ip log picked
      | bound none_ | wildcard none_ => cases none_
    | nothing left =>
      -- The source is then unspecified, and one that goes is not, but by the permission.
      have zero : (toAddress loc).zero = true := by
        cases from_ with
        | inCall names =>
          have names : udpNamed to_ = some loc := names
          unfold udpSourceLeft at left
          rw [names] at left
          split at left <;> simp_all [UdpLayerTop.toAddress_v4_zero]
        | bound none_ at_ => simp [udpSourceLeft, show udpNamed to_ = none from none_, at_] at left
        | wildcard _ _ zero => rw [zero]; cases to_.remote.address <;> rfl
      rcases udpSource_held goes with off | holds
      · rcases ends.check with ⟨-, boot, names, rfl⟩ | plain
        · have four := asked _ names
          cases remote : to_.remote.address with
          | V6 => rw [remote] at four; cases four
          | V4 => simp [udpSourceLeft, udpNamed, names, remote, boot] at left
        · obtain rfl : check = .Unspecified := off
          rcases plain with is_ | ⟨is_, -⟩ <;> cases is_
      · exact nomatch zero.symm.trans (source_held holds).1
  · rcases udpSource_held goes with zero | holds
    · exact .inr (.inl (unspecified_check ends zero).2)
    · rcases holdsSource_reads (source_held holds).2 with any_ | has
      · exact .inl (stands.settings.anyIp.trans any_)
      · exact .inr (.inr ((ipHas_iff stands.reached stands.holds.ip log _).mp has))
  · rcases ends.nonzero with ⟨_, -, _, is, some_⟩ | ⟨_, -, _, is, some_⟩ <;> rw [is] <;>
      exact fun zero => some_ (UScalar.eq_of_val_eq zero)
  · change _ + octets.length ≤ _
    rw [length]
    exact fits_of_interface stands.reached stands.holds
      (by cases is : to_.remote.address <;> rw [is] at fits <;> exact fits)
  · intro zero
    obtain rfl : check = .Unspecified := by cases check <;> first | rfl | cases zero
    obtain ⟨boot, -⟩ := unspecified_check ends rfl
    refine ⟨permitted.mpr boot, ?_⟩
    have boots := udpSource_boots goes rfl
    unfold UdpLayerRfc.bootSendOf at boots
    split at boots
    · rename_i remote_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at boots
      rw [show to_.remote.address = _ from remote_]
      exact ⟨rfl, congrArg UScalar.val boots.2⟩
    · cases boots

#print axioms queuedAs_of_ends

end StackAccept
