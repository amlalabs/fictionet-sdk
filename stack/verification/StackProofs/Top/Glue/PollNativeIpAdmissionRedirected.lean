import StackProofs.Top.Glue.PollNativeIpAdmissionKept
import IpLayer.Lemmas.Redirect

/-! A Redirect is learned: each owed message on its path takes the new gateway, one on the
path of the Redirect it replaces takes that path's own next hop again, and the others go on
as they are. Each new next hop is the one the host gives that message from then on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute IpLayerV4 IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackDriven (ipMem_laws)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {call : IpCallAt R MB} {host after : StackDifftest.StackHost R MB}

/-- An IPv4 datagram on a path names that path's source, destination and TOS. -/
theorem onPath4_names {frame : StackBoundary.Frame} {source destination : U32} {tos : U8}
    (on : OnPath4 frame (redirectPath source destination tos)) :
    wireSource4 frame.bytes = source ∧ wireDestination4 frame.bytes = destination ∧
      wireTos4 frame.bytes = tos := by
  obtain ⟨long, _, key⟩ := on
  have names (address : U32) (at_ : Nat) (same : slice frame.bytes at_ 4 = natBytes 4 address.val) :
      (⟨BitVec.ofNat 32 (be32 frame.bytes at_)⟩ : U32) = address := by
    have value : be32 frame.bytes at_ = address.val := by
      rw [← beNat_slice4, same, beNat_natBytes, Nat.mod_eq_of_lt (by simpa using u32_lt address)]
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat, value, Nat.mod_eq_of_lt (u32_lt address)]
  have octet : v4Tos frame.bytes = tos.val := congrArg PathKey.tos key
  refine ⟨names _ 12 (congrArg PathKey.source key), names _ 16 (congrArg PathKey.destination key), ?_⟩
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 8 _).toNat = _
  rw [BitVec.toNat_ofNat, octet]
  exact Nat.mod_eq_of_lt tos.hBounds

/-- On the path of the Redirect the host sends to the gateway it named. -/
private theorem hop4_taken {config : Config} {addresses : List Cidr4} {chosen : Option U32}
    {source destination gateway : U32} {tos : U8}
    (direct : direct4 (hostOf config addresses [] [] []) (natBytes 4 source.val) (natBytes 4 destination.val) = false)
    (plain : bcastHop4 addresses gateway = false) :
    hop4WithStatic config addresses (some (source, destination, tos, gateway)) chosen source destination tos =
      some gateway := by
  simp [hop4WithStatic, direct, gatewayHop4, plain]

/-- Off the path of the Redirect the host sends as if it had learned none. -/
private theorem hop4_other {config : Config} {addresses : List Cidr4} {chosen : Option U32}
    {source destination gateway from_ to_ : U32} {tos kind : U8}
    (other : ¬ (from_ = source ∧ to_ = destination ∧ kind = tos)) :
    hop4WithStatic config addresses (some (source, destination, tos, gateway)) chosen from_ to_ kind =
      hop4WithStatic config addresses none chosen from_ to_ kind := by
  have flipped : ¬ (source = from_ ∧ destination = to_ ∧ tos = kind) :=
    fun h => other ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  simp only [hop4WithStatic, ite_eq_right flipped]

/-- `hop4_taken` for the host's reading: also from an address it only takes in, when the
destination is not on-link from there. -/
private theorem nextHop4_taken {view : IpAdmissionView} {clock : U64} {source destination gateway : U32} {tos : U8}
    (learned : view.redirect4 = some (source, destination, tos, gateway))
    (near : (view.takes4 source && takenDirect4 view.addresses4 source destination) = false)
    (direct : direct4 (hostOf view.config view.addresses4 [] [] []) (natBytes 4 source.val)
      (natBytes 4 destination.val) = false)
    (plain : bcastHop4 view.addresses4 gateway = false) :
    view.nextHop4 clock source destination tos = some gateway := by
  rw [IpAdmissionView.nextHop4, near, learned, hop4_taken direct plain]
  rfl

/-- `hop4_other` for the host's reading. -/
private theorem nextHop4_other {view : IpAdmissionView} {clock : U64}
    {source destination gateway from_ to_ : U32} {tos kind : U8}
    (learned : view.redirect4 = some (source, destination, tos, gateway))
    (other : ¬ (from_ = source ∧ to_ = destination ∧ kind = tos)) :
    view.nextHop4 clock from_ to_ kind =
      IpAdmissionView.nextHop4 { view with redirect4 := none } clock from_ to_ kind := by
  rw [IpAdmissionView.nextHop4, learned, hop4_other other]
  rfl

/-- An entry on an IPv4 path is an IPv4 message. -/
private theorem onPath4_family {entry : IpOwedEntry} (decided : entry.Decided) {path : PathKey}
    (on : OnPath4 entry.frame path) : entry.frame.nextHop.length = 4 := by
  by_contra six
  have whole := decided.whole
  rw [WholeOwed, ite_eq_right six] at whole
  have version : byteAt entry.frame.bytes 0 / 16 = 6 := whole.2
  rw [on.2.1] at version
  cases version

/-- A new IPv4 next hop leaves all that is asked of an IPv4 message: only its octets count. -/
private theorem newHop4 {view : IpAdmissionView} {clock : U64} {frame : StackBoundary.Frame} {hop : List UInt8}
    (four : frame.nextHop.length = 4) (gives : view.hop clock frame = some hop) :
    owedFamily { frame with nextHop := hop } = owedFamily frame ∧
    (WholeOwed { frame with nextHop := hop } ↔ WholeOwed frame) ∧
    (∀ other : IpAdmissionView, other.admits { frame with nextHop := hop } ↔ other.admits frame) ∧
    view.hop clock { frame with nextHop := hop } = some hop := by
  have len : hop.length = 4 := by
    rw [IpAdmissionView.hop, ite_eq_left four] at gives
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp gives
    exact length_natBytes _ _
  rw [← gives]
  simp only [owedFamily, WholeOwed, IpAdmissionView.admits, IpAdmissionView.hop, four, len, ite_true,
    implies_true, and_true]

/-- The end of `handle_redirect`, once the Redirect is taken. -/
theorem IpOwedKept.redirect_taken {sender : U32} {message : Slice U8} (of : Redirected call host sender message)
    (learns : redirectLearned host sender message = ok true) {source destination gateway : U32} {tos : U8} {back : Option U32}
    {first second : icmp.Icmp (fictionet_stack.IpArena R MB) _ _ _ _ _ _ _ _ _ _}
    (direct : Host.is_direct4 (ipMem R MB) host source destination = ok false)
    (plain : v4.broadcast_hop4 (ipMem R MB) host gateway = ok false)
    (asked : (if (host.redirect4_set && ((host.redirect4_src != source || host.redirect4_dst != destination) ||
          host.redirect4_tos != tos)) = true then
        Host.next_hop4_for_at (ipMem R MB) { host with redirect4_set := false } host.redirect4_src
          host.redirect4_dst host.redirect4_tos host.now
      else ok none) = ok back)
    (restored : (match back with
      | none => ok host.icmp
      | some hop => icmp.Icmp.reroute4 (ipMem R MB) host.icmp host.redirect4_src host.redirect4_dst
          host.redirect4_tos hop) = ok first)
    (ran : v4.handle_redirect (ipMem R MB) host sender message = ok { host with
      last4 := (0#u32, none), icmp := second, last4_until := core.num.U64.MAX,
      redirect4_src := source, redirect4_dst := destination, redirect4_tos := tos,
      redirect4_set := true, redirect4_gw := gateway })
    (taken : icmp.Icmp.reroute4 (ipMem R MB) first source destination tos gateway = ok second) :
    IpOwedKept call host { host with
      last4 := (0#u32, none), icmp := second, last4_until := core.num.U64.MAX,
      redirect4_src := source, redirect4_dst := destination, redirect4_tos := tos,
      redirect4_set := true, redirect4_gw := gateway } [.redirect sender message] := by
  have former : ∀ hop, back = some hop →
      ¬ (host.redirect4_src = source ∧ host.redirect4_dst = destination ∧ host.redirect4_tos = tos) ∧
      Host.next_hop4_for_at (ipMem R MB) { host with redirect4_set := false } host.redirect4_src
        host.redirect4_dst host.redirect4_tos host.now = ok (some hop) := by
    intro hop is
    rw [is] at asked
    split at asked
    · rename_i replaced
      exact ⟨fun same => by simp [same.1, same.2.1, same.2.2] at replaced, asked⟩
    · cases Library.ok_inj asked
  intro book here time
  let path := redirectPath source destination tos
  let old := redirectPath host.redirect4_src host.redirect4_dst host.redirect4_tos
  have ring (view : IpAdmissionView) (clock : U64) : Owes (ipMem R MB) second (book.pending.map fun entry =>
      (IpOwedEntry.redirect view clock (redirectGives path old gateway back) entry).frame) ∧
      second.count = host.icmp.count := by
    have step : ∃ middle, Owes (ipMem R MB) first middle ∧ first.count = host.icmp.count ∧
        middle = book.pending.map fun entry => match back with
          | none => entry.frame
          | some hop => rerouteFrame old (natBytes 4 hop.val) entry.frame := by
      cases back with
      | none =>
        cases Library.ok_inj restored
        exact ⟨_, here.ring, rfl, rfl⟩
      | some hop =>
        obtain ⟨_, post⟩ := reroute4_spec (ipMem R MB) ipMem_laws host.icmp _ host.redirect4_src
          host.redirect4_dst host.redirect4_tos hop here.ring here.count
        cases Library.ok_inj (post.run.symm.trans restored)
        exact ⟨_, post.owes, post.count_eq, by rw [List.map_map]; rfl⟩
    obtain ⟨middle, owed, count, is⟩ := step
    obtain ⟨_, post⟩ := reroute4_spec (ipMem R MB) ipMem_laws first _ source destination tos gateway owed
      (by rw [count]; exact here.count)
    cases Library.ok_inj (post.run.symm.trans taken)
    refine ⟨?_, post.count_eq.trans count⟩
    have owes := post.owes
    rw [is, List.map_map] at owes
    convert owes using 2
    funext entry
    have onSame (frame : StackBoundary.Frame) (hop : List UInt8) :
        OnPath4 (rerouteFrame old hop frame) path ↔ OnPath4 frame path := by
      unfold OnPath4; rw [rerouteFrame_bytes]
    change (IpOwedEntry.redirect _ _ _ entry).frame = rerouteFrame path _ _
    unfold IpOwedEntry.redirect redirectGives
    by_cases new : OnPath4 entry.frame path
    · rw [ite_eq_left new]
      cases back with
      | none => exact (rerouteFrame_of _ _ _ new).symm
      | some hop =>
        dsimp only
        rw [rerouteFrame_of _ _ _ ((onSame _ _).mpr new)]
        by_cases before : OnPath4 entry.frame old
        · rw [rerouteFrame_of _ _ _ before]
        · rw [rerouteFrame_of_not _ _ _ before]
    · rw [ite_eq_right new]
      cases back with
      | none =>
        dsimp only [Option.map_none]
        rw [rerouteFrame_of_not _ _ _ new, ite_self]
      | some hop =>
        dsimp only
        rw [rerouteFrame_of_not _ _ _ (fun on => new ((onSame _ _).mp on))]
        by_cases before : OnPath4 entry.frame old
        · rw [ite_eq_left before, rerouteFrame_of _ _ _ before]; rfl
        · rw [ite_eq_right before, rerouteFrame_of_not _ _ _ before]
  let after : StackDifftest.StackHost R MB := { host with
    last4 := (0#u32, none), icmp := second, last4_until := core.num.U64.MAX,
    redirect4_src := source, redirect4_dst := destination, redirect4_tos := tos,
    redirect4_set := true, redirect4_gw := gateway }
  have settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after) := fun family => by
    cases family <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have addresses : (ipAdmissionView after).addresses4 = host.v4.to_slice.val.take host.v4_len.val := by
    simp [ipAdmissionView, after]
  have far : direct4 (hostOf host.config (ipAdmissionView after).addresses4 [] [] [])
        (natBytes 4 source.val) (natBytes 4 destination.val) = false ∧
      ((ipAdmissionView after).takes4 source &&
        takenDirect4 (ipAdmissionView after).addresses4 source destination) = false := by
    have ours := (ipAdmissionView_reads host here.fits4 here.fits6).takes4_run source
    obtain ⟨_, ran, meaning⟩ := ok_of_spec (is_direct4_taken_spec (ipMem R MB) host [] [] [] host.v4.to_slice rfl
      (by simpa using here.fits4) source destination ours)
    rw [Library.ok_inj (ran.symm.trans direct), ← addresses] at meaning
    exact Bool.or_eq_false_iff.mp meaning.symm
  have legal : bcastHop4 (ipAdmissionView after).addresses4 gateway = false := by
    obtain ⟨_, ran, meaning⟩ := ok_of_spec (broadcast_hop4_spec (ipMem R MB) host host.v4.to_slice rfl
      (by simpa using here.fits4) gateway)
    rw [addresses, ← meaning]
    exact Library.ok_inj (ran.symm.trans plain)
  have valid : ∀ entry ∈ book.pending, ∀ hop, redirectGives path old gateway back entry = some hop →
      owedFamily entry.frame = .V4 ∧ (ipAdmissionView after).hop after.now entry.frame = some hop := by
    intro entry listed hop gives
    unfold redirectGives at gives
    split at gives
    · rename_i on
      have four := onPath4_family (here.decided entry listed) on
      obtain ⟨from_, to_, kind⟩ := onPath4_names on
      refine ⟨ite_eq_left four, ?_⟩
      rw [IpAdmissionView.hop, ite_eq_left four, IpAdmissionView.hop4, from_, to_, kind]
      have chosen := nextHop4_taken (view := ipAdmissionView after) (clock := after.now) (tos := tos)
        rfl far.2 far.1 legal
      exact (congrArg _ chosen).trans gives
    · split at gives
      swap
      · cases gives
      rename_i on
      have four := onPath4_family (here.decided entry listed) on
      obtain ⟨from_, to_, kind⟩ := onPath4_names on
      refine ⟨ite_eq_left four, ?_⟩
      cases back with
      | none => cases gives
      | some gone =>
        obtain ⟨other, ran⟩ := former gone rfl
        have reads := ipAdmissionView_reads { host with redirect4_set := false } here.fits4 here.fits6
        have answer := Library.ok_inj ((reads.next_hop4_run _ _ _ _).symm.trans ran)
        rw [IpAdmissionView.hop, ite_eq_left four, IpAdmissionView.hop4, from_, to_, kind]
        exact (congrArg _ ((nextHop4_other (view := ipAdmissionView after) rfl other).trans answer)).trans gives
  have same (entry : IpOwedEntry) : (IpOwedEntry.redirect (ipAdmissionView after) after.now
      (redirectGives path old gateway back) entry).id = entry.id := by
    unfold IpOwedEntry.redirect; split <;> rfl
  have ids : (book.pending.map (IpOwedEntry.redirect (ipAdmissionView after) after.now
      (redirectGives path old gateway back))).map (·.id) = book.pending.map (·.id) := by
    rw [List.map_map]; exact List.map_congr_left fun entry _ => same entry
  refine (IpOwedStep.redirected of learns ran settings rfl asked valid).kept ⟨here.fits4, here.fits6, ?_, ?_, ?_, ?_, ?_,
    here.decidedLeft, ?_, here.currentSent⟩ time rfl
  · rw [(ring (ipAdmissionView after) after.now).2]; exact here.count
  · rw [List.map_map]; exact (ring (ipAdmissionView after) after.now).1
  · have names := here.names
    rw [← ids] at names
    exact names
  · have order := here.order
    rw [← ids] at order
    exact order
  · intro kept listed
    obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
    have decided := here.decided entry there
    unfold IpOwedEntry.redirect
    split
    swap
    · exact decided
    rename_i hop gives
    obtain ⟨four, route⟩ := valid entry there hop gives
    have four : entry.frame.nextHop.length = 4 := by
      by_contra six
      rw [owedFamily, ite_eq_right six] at four
      cases four
    obtain ⟨_, whole, admits, routed⟩ := newHop4 four route
    exact ⟨whole.mpr decided.whole, (admits _).mpr decided.source, routed, decided.bytes, decided.tos⟩
  · intro kept listed
    obtain ⟨entry, there, rfl⟩ := List.mem_map.mp listed
    have current := here.current entry there
    have source := current.1.trans (settings _)
    unfold IpOwedEntry.redirect
    split
    swap
    · exact ⟨source, current.2.trans (settings _)⟩
    rename_i hop gives
    obtain ⟨four, route⟩ := valid entry there hop gives
    have four : entry.frame.nextHop.length = 4 := by
      by_contra six
      rw [owedFamily, ite_eq_right six] at four
      cases four
    refine ⟨?_, .refl _ _⟩
    change entry.source.SameSettings (owedFamily { entry.frame with nextHop := hop }) _
    rw [(newHop4 four route).1]
    exact source

/-- `v4::handle_redirect`, for the Redirect this call decodes: the Redirect is learned, or it is
not one the host learns from. -/
theorem IpOwedKept.redirect {sender : U32} {message : Slice U8} (of : Redirected call host sender message)
    (run : v4.handle_redirect (ipMem R MB) host sender message = ok after) :
    IpOwedKept call host after [.redirect sender message] := by
  have nothing (ignores : redirectLearned host sender message = ok false) (same : ok host = ok after) :
      IpOwedKept call host after [.redirect sender message] := by
    cases Library.ok_inj same
    exact fun book here time => (IpOwedStep.ignored of ignores run).kept here time rfl
  have ran := run
  have tell : ∀ answer, redirectLearned host sender message = ok answer →
      redirectLearned host sender message = ok answer := fun _ told => told
  conv at tell => enter [answer, 1, 1]; unfold redirectLearned
  unfold v4.handle_redirect at run
  dsimp only at run
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · exact nothing (tell _ (by rw [ite_eq_left is])) run
  rw [ite_eq_right is] at tell
  obtain ⟨_, code, run⟩ := Library.bind_ok_inv run
  rw [code, bind_ok] at tell
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · exact nothing (tell _ (by rw [ite_eq_left is])) run
  rw [ite_eq_right is] at tell
  iterate 8
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, bind_ok] at tell
  obtain ⟨words, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, again, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj (read.symm.trans again)
  simp only [read, bind_ok] at tell
  iterate 2
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, bind_ok] at tell
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · exact nothing (tell _ (by rw [ite_eq_left is])) run
  rw [ite_eq_right is] at tell
  obtain ⟨near, read, run⟩ := Library.bind_ok_inv run
  rw [read, bind_ok] at tell
  cases near with
  | false => exact nothing (tell _ (by simp)) run
  | true =>
  simp only [↓reduceIte] at tell run
  iterate 2
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, bind_ok] at tell
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · exact nothing (tell _ (by rw [ite_eq_left is, bind_ok, ite_eq_left rfl])) run
  rw [ite_eq_right is] at tell
  obtain ⟨broadcast, plain, run⟩ := Library.bind_ok_inv run
  rw [plain, bind_ok] at tell
  cases broadcast with
  | true => exact nothing (tell _ rfl) run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at tell run
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · exact nothing (tell _ (by rw [ite_eq_left is])) run
  rw [ite_eq_right is] at tell
  obtain ⟨ours, read, run⟩ := Library.bind_ok_inv run
  rw [read, bind_ok] at tell
  cases ours with
  | true => exact nothing (tell _ rfl) run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at tell run
  iterate 5
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, bind_ok] at tell
  obtain ⟨source, read, run⟩ := Library.bind_ok_inv run
  rw [read, bind_ok] at tell
  obtain ⟨sent, read, run⟩ := Library.bind_ok_inv run
  rw [read, bind_ok] at tell
  cases sent with
  | false => exact nothing (tell _ rfl) run
  | true =>
  simp only [↓reduceIte] at tell run
  iterate 4
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    rw [read, bind_ok] at tell
  obtain ⟨destination, read, run⟩ := Library.bind_ok_inv run
  rw [read, bind_ok] at tell
  obtain ⟨near, direct, run⟩ := Library.bind_ok_inv run
  rw [direct, bind_ok] at tell
  cases near with
  | true => exact nothing (tell _ rfl) run
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte] at tell run
  obtain ⟨hop, read, run⟩ := Library.bind_ok_inv run
  rw [read, bind_ok] at tell
  cases hop with
  | none => exact nothing (tell _ rfl) run
  | some hop =>
  dsimp only at tell run
  rcases branch_inv run with ⟨is, run⟩ | ⟨is, run⟩
  · exact nothing (tell _ (by simpa using is)) run
  have same : hop = sender := UScalar.eq_of_val_eq (by simpa using is)
  have learns := tell true (by rw [same]; simp)
  obtain ⟨first, restored, run⟩ := Library.bind_ok_inv run
  obtain ⟨second, taken, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  split at restored
  · rename_i replaced
    obtain ⟨back, former, restored⟩ := Library.bind_ok_inv restored
    refine .redirect_taken of learns (back := back) direct plain (by rw [ite_eq_left replaced]; exact former) ?_ ran taken
    cases back <;> exact restored
  · rename_i kept
    exact .redirect_taken of learns (back := none) direct plain (by rw [ite_eq_right kept]) restored ran taken

end StackGlue.Poll
