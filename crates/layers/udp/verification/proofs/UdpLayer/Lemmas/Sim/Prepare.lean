import AddressOctets
import UdpLayer.Lemmas.Sim.Errored
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Inv.Sim.Frame
import RfcFormUdpCoherentView

/-! # Shared facts of the sending steps

The host's addresses are neither group nor zero addresses (`hostAddr*`),
`factsCoherent_of_cfg`, the sends of all rows less one (`perm_flatMap_remove`),
and `RunSteps`, a chain of factual `rfc/udp` steps. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))

theorem hostAddr4_not_group {s4 : U32} (h : group4 s4 = ok false) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V4 (core.num.U32.to_be_bytes s4))
  simp only [lift, bind_ok, from_to_u32] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

theorem hostAddr6_not_group {s6 : U128} (h : group6 s6 = ok false) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V6 (core.num.U128.to_be_bytes s6))
  simp only [lift, bind_ok, from_to_u128] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

private theorem eq_replicate_zero_of_all {l : List U8} (h : (octs l).all (· == 0) = true) :
    l = List.replicate l.length 0#u8 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have hb : b = 0#u8 := UScalar.eq_of_val_eq (by
      have := congrArg UInt8.toNat h.1; simpa [UInt8.toNat] using this)
    rw [hb, List.length_cons, List.replicate_succ]
    exact congrArg (0#u8 :: ·) (ih h.2)

theorem hostAddr4_not_zero {s4 : U32} (h : s4 ≠ 0#u32) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).zero = false := by
  cases hz : (toAddress (.V4 (core.num.U32.to_be_bytes s4))).zero
  · rfl
  · exfalso; apply h
    have heq := eq_replicate_zero_of_all hz
    have harr : core.num.U32.to_be_bytes s4 = Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8] := by
      apply Std.Array.ext
      rw [heq]; simp
    have h0 := congrArg core.num.U32.from_be_bytes harr
    rw [from_to_u32] at h0
    rw [h0]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    decide

theorem hostAddr6_not_zero {s6 : U128} (h : s6 ≠ 0#u128) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).zero = false := by
  cases hz : (toAddress (.V6 (core.num.U128.to_be_bytes s6))).zero
  · rfl
  · exfalso; apply h
    have heq := eq_replicate_zero_of_all hz
    have harr : core.num.U128.to_be_bytes s6 = Std.Array.make 16#usize (List.replicate 16 0#u8) := by
      apply Std.Array.ext
      rw [heq]; simp
    have h0 := congrArg core.num.U128.from_be_bytes harr
    rw [from_to_u128] at h0
    rw [h0]
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    decide

/-- An address that is not zero and not a group address, read as `rfc/udp`'s. -/
theorem unicast_valid {a : fictionet_core.addresses.Address} (h : Unicast a) :
    (toAddress a).groupAddress = false ∧ (toAddress a).zero = false := by
  cases a with
  | V4 o =>
    have hg := hostAddr4_not_group (s4 := core.num.U32.from_be_bytes o) (by rw [UdpEffect.group4_eq, h.2])
    have hz := hostAddr4_not_zero h.1
    rw [AddressOctets.u32_to_from] at hg hz; exact ⟨hg, hz⟩
  | V6 o =>
    have hg := hostAddr6_not_group (s6 := core.num.U128.from_be_bytes o) (by rw [UdpEffect.group6_eq, h.2])
    have hz := hostAddr6_not_zero h.1
    rw [AddressOctets.u128_to_from] at hg hz; exact ⟨hg, hz⟩

/-- The configuration's `Udp.Host.Facts` are coherent (`Facts.Coherent`)
whenever `CfgOk c`, `facts.ephemeral.Permitted`, and every environment draw
is valid for `facts.ephemeral`. -/
theorem factsCoherent_of_cfg {c : Cfg} (hcfg : CfgOk c) (facts : Udp.Host.Facts)
    (hset : facts.settings = { receiveBuffer := some c.cap })
    (hsbuf : facts.sendBuffer = some c.cap)
    (hmopt : facts.maxSendOptions = some 0)
    (hhosts : facts.hostAddresses = hostAddressesOf c)
    (htp : facts.sendTunnelPorts = Udp.noTunnelPorts)
    (hfrag : facts.localFragmentation = false)
    (hsend : facts.sendFacts = sendFactsOf c)
    (hview : facts.host = hostViewOf c)
    (hef : facts.ephemeral.Permitted)
    (hdraw : ∀ k ports req, (facts.ephemeralDraw k ports req).Valid facts.ephemeral) :
    facts.Coherent := by
  have hvalid : ∀ a ∈ hostAddressesOf c, a.groupAddress = false ∧ a.zero = false := by
    have hlisted : ∀ a ∈ listedAddressesOf c, a.groupAddress = false ∧ a.zero = false := by
      simp only [listedAddressesOf, List.forall_mem_append]
      refine ⟨⟨⟨fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_⟩, fun a ha => ?_⟩
      · by_cases hc4 : c.s4 = 0#u32
        · simp [hc4] at ha
        · simp only [hc4, ↓reduceIte, List.mem_singleton] at ha
          subst ha
          exact ⟨hostAddr4_not_group (hcfg.s4_not_group hc4), hostAddr4_not_zero hc4⟩
      · by_cases hc6 : c.s6 = 0#u128
        · simp [hc6] at ha
        · simp only [hc6, ↓reduceIte, List.mem_singleton] at ha
          subst ha
          exact ⟨hostAddr6_not_group (hcfg.s6_not_group hc6), hostAddr6_not_zero hc6⟩
      · simp only [List.mem_map, List.mem_filter, bne_iff_ne] at ha
        obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := ha
        exact ⟨hostAddr4_not_group (hcfg.addrs4 x hx).1, hostAddr4_not_zero hx0⟩
      · simp only [List.mem_map, List.mem_filter, bne_iff_ne] at ha
        obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := ha
        exact ⟨hostAddr6_not_group (hcfg.addrs6_not_group x hx), hostAddr6_not_zero hx0⟩
    intro a ha
    cases hon : c.addrs.any_ip
    · rw [hostAddressesOf_any_ip_off hon] at ha
      exact hlisted a ha
    · simp only [hostAddressesOf, hon, List.mem_append, List.mem_map] at ha
      rcases ha with ha | ⟨x, hx, rfl⟩
      · exact hlisted a ha
      · exact unicast_valid ((mem_everyUnicast x).1 hx)
  refine (Udp.Host.coherent_iff facts).2
    { host_addresses := by rw [hview, hhosts]; rfl
      receive_buffer := by
        rw [hset]; intro cap hc; simp only [Option.some.injEq] at hc; subst hc; exact hcfg.min_receive_buffer
      send_buffer := by
        rw [hsbuf]; intro cap hc; simp only [Option.some.injEq] at hc; subst hc; exact hcfg.min_receive_buffer
      unicast := by rw [hhosts]; exact hvalid
      source_sound := ⟨by rw [hview]; exact hvalid, ?_⟩
      ephemeral := hef
      draw_valid := hdraw
      send := fun ports boots req => ?_ }
  · intro remote tos a hget
    rw [hview] at hget
    simp only [hostViewOf] at hget
    cases remote with
    | v4 d hd =>
      simp only [Udp.Host.Address.isV4, ↓reduceIte] at hget
      by_cases hc4 : c.s4 = 0#u32
      · simp [hc4] at hget
      · simp only [hc4, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact ⟨by rw [hview]; exact listed_mem_hostAddressesOf (by simp [listedAddressesOf, hc4]),
          by simp [Udp.Host.Address.sameFamily, toAddress, Udp.Host.Address.isV4]⟩
    | v6 d hd =>
      simp only [Udp.Host.Address.isV4, Bool.false_eq_true, ↓reduceIte] at hget
      by_cases hc6 : c.s6 = 0#u128
      · simp [hc6] at hget
      · simp only [hc6, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        exact ⟨by rw [hview]; exact listed_mem_hostAddressesOf (by simp [listedAddressesOf, hc6]),
          by simp [Udp.Host.Address.sameFamily, toAddress, Udp.Host.Address.isV4]⟩
  · cases facts
    dsimp only at hsend hhosts htp hfrag hview hsbuf hmopt
    subst hsend hhosts htp hfrag hview hsbuf hmopt
    exact
      { host_addresses := rfl, tunnel_ports := rfl, local_fragmentation := rfl, send_buffer := rfl,
        max_options := rfl, owns_source_port := fun _ => rfl, bootstrap := rfl,
        no_route := fun _ => Or.inl rfl, chosen_source := rfl
        mms_s := fun _ _ => by simp only [sendFactsOf, hostViewOf]; cases req.destination.isV4 <;> rfl }

/-- Move one element of row `k`'s list in front of the concatenated lists. -/
theorem perm_flatMap_head {α : Type} (g : Nat → List α) (n k : Nat)
    (x : α) (rest : List α) (inside : k < n) (head : (g k).Perm (x :: rest)) :
    ((List.range n).flatMap g).Perm
      (x :: (List.range n).flatMap fun i => if i = k then rest else g i) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    by_cases e : k = m
    · subst e
      have hpre : (List.range k).flatMap (fun i => if i = k then rest else g i) =
          (List.range k).flatMap g := by
        apply List.flatMap_congr
        intro i hi
        rw [List.mem_range] at hi
        simp [show i ≠ k by omega]
      rw [hpre]
      simp only [↓reduceIte]
      exact (head.append_left _).trans List.perm_middle
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => e h.symm
      simp only [hne, ↓reduceIte]
      exact ((ih hlt).append_right (g m)).trans (by simp only [List.cons_append]; exact .refl _)

/-- Taking one element of row `k`'s list out of the concatenated lists takes it
out of any permutation `L` of them. -/
theorem perm_flatMap_remove {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (rest L : List α)
    (hk : k < n) (hgk : (g k).Perm (x :: rest)) (hperm : ((List.range n).flatMap g).Perm L) :
    ∃ pre post, L = pre ++ x :: post ∧
      ((List.range n).flatMap (fun i => if i = k then rest else g i)).Perm (pre ++ post) := by
  have h1 : L.Perm (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)) :=
    hperm.symm.trans (perm_flatMap_head g n k x rest hk hgk)
  obtain ⟨pre, post, hL⟩ := List.append_of_mem (h1.mem_iff.2 List.mem_cons_self)
  refine ⟨pre, post, hL, ?_⟩
  have h2 : (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)).Perm
      (x :: (pre ++ post)) := by
    rw [hL] at h1
    exact h1.symm.trans List.perm_middle
  exact (List.perm_cons x).1 h2

/-- A datagram `fits_family` refuses fits no `rfc/udp` send. -/
theorem not_fits_rfc (r : fictionet_core.addresses.Address) (len s4 s6 : Usize)
    (hf : fits_family r len s4 s6 ≠ ok true) :
    ∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
      req.destination.isV4 = (match (generalizing := false) r with | .V4 _ => true | .V6 _ => false) →
      req.data.length = len.val → req.options = [] → req.srcPort < 65536 →
      req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
      f.mmsS = (match (generalizing := false) r with | .V4 _ => s4.val | .V6 _ => s6.val) →
      ¬ Udp.Host.SendFits f req := by
  intro f req h1 h2 h3 h4 h5 h6 hroute h7 hfits
  obtain ⟨b3, hb3, hb3v⟩ : ∃ b3, fits_family r len s4 s6 = ok b3 ∧
      (b3 = true ↔ Udp.Host.SendFits f req) := by
    revert h1 h7
    rcases r with a | a <;> intro h1 h7
    · exact UdpLayerSend.fits_family_rfc (.V4 a) len s4 s6 f req h1 h2 h3 hroute h4 h5 h6 h7
    · exact UdpLayerSend.fits_family_rfc (.V6 a) len s4 s6 f req h1 h2 h3 hroute h4 h5 h6 h7
  exact hf (by rw [hb3, hb3v.2 hfits])

/-- A chain of factual `rfc/udp` steps from `q` to `q'`. -/
inductive RunSteps (facts : Udp.Host.Facts) :
    Udp.Host.Run → List (Udp.Host.Ev Msg) → Udp.Host.Run → Prop
  | nil {q : Udp.Host.Run} : RunSteps facts q [] q
  | cons {q q1 q2 : Udp.Host.Run} {e : Udp.Host.Ev Msg} {es : List (Udp.Host.Ev Msg)} :
      e.Factual facts q → Udp.Host.RunStep q e q1 → RunSteps facts q1 es q2 →
      RunSteps facts q (e :: es) q2

/-- `held_source` answers `false` for a datagram that does not fit. -/
theorem held_source_false_of_unfit
    (self : Udp X M P R AD) (m : Meta) (a : UdpEffect.AddressLists)
    (hA : UdpEffect.ReadsAs mem.AddressListInst self.addresses a)
    (hf : fits_family m.remote m.len self.size4_max self.size6_max = ok false) :
    Udp.held_source mem self m = ok false := by
  obtain ⟨b, hb⟩ := UdpQueue.same_family_total m.local m.remote
  have hsc := UdpEffect.check_eq hA self.source4 self.source6 m.local
  unfold Udp.held_source
  simp only [hb, hsc, hf, bind_ok]
  cases UdpEffect.checkOf self.source4 self.source6 a m.local <;> simp

theorem runs_of_runSteps {facts : Udp.Host.Facts} {l es : List (Udp.Host.Ev Msg)}
    {q q' : Udp.Host.Run}
    (hr : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (hs : RunSteps facts q es q') :
    Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ es) q' := by
  induction hs generalizing l with
  | nil => simpa using hr
  | @cons _ _ _ e es hf hstep _ ih =>
    rw [show l ++ (e :: es) = (l ++ [e]) ++ es by simp]
    exact ih (Rfc.Runs.snoc hr ⟨hf, hstep⟩)

end UdpLayerSim
