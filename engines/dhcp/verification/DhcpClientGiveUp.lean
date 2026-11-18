import DhcpClientExpiry
import DhcpClientChoose

/-! # Giving up

`give_up_spec`: the translated `give_up` is `giveUpClient` (RFC 2131
sections 3.1, 3.2 and 4.4.3), in every phase. An unanswered INFORM ends
with the defaults (`informDefaults`, by `defaults_spec`); an unanswered
reboot binds to the remembered lease when the configuration allows it,
the lease has not expired and no DHCPNAK refused it (`may_fall_back_spec`,
`fall_back_spec`); anything else gives up and starts again
(`fail_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The broadcast address of `x` under mask `m`, as the spec reads it
(RFC 1122 section 3.3.6). -/
theorem w32_broadcast_of (x m : U32) :
    w32 (x ||| ~~~m) = DhcpHostDefaults.broadcastAddress (w32 x) (w32 m) := by
  unfold DhcpHostDefaults.broadcastAddress
  apply UInt32.toNat_inj.mp
  rw [w32_toNat, UInt32.toNat_or, UInt32.toNat_not, w32_toNat, w32_toNat]
  have hn : (~~~m).val = UInt32.size - 1 - m.val := by
    show (~~~m).bv.toNat = _
    rw [show (~~~m).bv = ~~~m.bv from rfl, BitVec.toNat_not]
    rfl
  have ho : (x ||| ~~~m).val = x.val ||| (~~~m).val := by
    show (x ||| ~~~m).bv.toNat = _
    rw [show (x ||| ~~~m).bv = x.bv ||| (~~~m).bv from rfl, BitVec.toNat_or]
    rfl
  rw [ho, hn]

/-- The empty code set has no code. -/
theorem has_none (code : UInt8) : has Codes.NONE code = false := by
  have h0 : ∀ i : Nat, (([0#u64, 0#u64, 0#u64, 0#u64] : List U64)[i]?.getD 0#u64) = 0#u64 := by
    intro i
    rcases i with _ | _ | _ | _ | i <;> simp
  simp [has, Codes.NONE, h0]

theorem filter_none (fb : List DhcpEngineSpec.Parameter) :
    fb.filter (fun p => !has Codes.NONE p.code) = fb := by
  simp [has_none]

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- `defaults_configuration` is `informDefaults`. -/
theorem defaults_spec {s : Client B OFFERS OUT} (hfix : Fixed c s) (address : U32) :
    ∃ x, Client.defaults_configuration inst cl s address = ok x ∧
      configuration msg (s.config.fallback.val.map parameter) x =
        DhcpEngineSpec.informDefaults c (w32 address) := by
  have hfb := hfix.config.fallback
  have hbc := hfix.fallbackBroadcast
  have hmk := hfix.fallbackMask
  rw [← hfb]
  unfold Client.defaults_configuration DhcpEngineSpec.informDefaults DhcpEngineSpec.configured
    DhcpEngineSpec.broadcastDefault
  simp only [List.filter_nil, List.any_nil, Bool.not_false, List.filter_true, List.nil_append]
  cases hb : s.fallback_broadcast
  · have hany : (c.fallback.any fun p => p.code == 28) = false := by rw [← hbc, hb]
    cases hm : s.fallback_mask with
    | none =>
      rw [hm] at hmk
      refine ⟨_, rfl, ?_⟩
      simp only [configuration, filter_none, hany]
      unfold fallbackMask at hmk
      split at hmk
      · simp at hmk
      · rename_i hfind
        simp
    | some m =>
      rw [hm] at hmk
      simp only [lift, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [configuration, filter_none, hany, Bool.false_eq_true,
        ↓reduceIte]
      unfold fallbackMask at hmk
      split at hmk
      · rename_i mask hfind
        simp only [Option.map_some, Option.some.injEq] at hmk
        simp [← hmk, w32_broadcast_of, hfind]
      · simp at hmk
  · have hany : (c.fallback.any fun p => p.code == 28) = true := by rw [← hbc, hb]
    simp only [↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp [configuration, filter_none, hany]

/-- `fail`: the failure notice, then a restart. -/
theorem fail_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a)
    (hroom : a.outputs.length < c.outputCapacity) :
    ∃ s', Client.fail inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.restartClient r
        { a with outputs := a.outputs ++ [.notice .failedAndRestarting] }) ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl) s xs hq hlen
    (Output.Notice Notice.FailedAndRestarting)
  have h1 : Related msg c { s with outputs := q }
      { view msg s xs with
        outputs := (view msg s xs).outputs ++ [.notice .failedAndRestarting] } := by
    refine ⟨h.fixed, h.rows, xs ++ [Output.Notice Notice.FailedAndRestarting], hq', ?_⟩
    simp [view, output, notice, offers]
  have hw1 : Within
      { view msg s xs with
        outputs := (view msg s xs).outputs ++ [.notice .failedAndRestarting] } := hw
  obtain ⟨s', hs', hr', -, hfr⟩ := restart_spec (inst := inst) (cl := cl) he h1 hw1 0#u64 (by simp)
  refine ⟨s', ?_, by simpa using hr',
    (Frame.of_eq rfl rfl (Or.inl rfl) : Frame msg c s { s with outputs := q }).trans hfr⟩
  unfold Client.fail Client.notice
  simp only [hpush, bind_ok]
  exact hs'

/-- `give_up_inform`: INFORMED, no retransmission, and the defaults. -/
theorem give_up_inform_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hroom : a.outputs.length < c.outputCapacity) :
    ∃ s', Client.give_up_inform inst cl s = ok s' ∧
      Related msg c s' { a with
        phase := .informed
        nextAt := none
        outputs := a.outputs ++ [.notice (.defaultsForInform
          (DhcpEngineSpec.informDefaults c (a.informAddress.getD 0)))] } ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  let s0 : Client B OFFERS OUT := { s with next_at := none, phase := Phase.Informed }
  have haddr : ∃ x, Client.inform_or_zero inst cl s = ok x ∧
      w32 x = ((view msg s xs).informAddress.getD 0) := by
    unfold Client.inform_or_zero
    cases hi : s.inform_address with
    | none => exact ⟨_, rfl, by simp [view, hi, w32_zero]⟩
    | some x => exact ⟨_, rfl, by simp [view, hi]⟩
  obtain ⟨x, hx, hxv⟩ := haddr
  obtain ⟨d, hd, hdv⟩ := defaults_spec (inst := inst) (cl := cl) (msg := msg) (s := s0)
    h.fixed x
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl) s0 xs hq hlen
    (Output.Notice (Notice.DefaultsForInform d))
  refine ⟨{ s0 with outputs := q }, ?_, ⟨h.fixed, h.rows,
    xs ++ [Output.Notice (Notice.DefaultsForInform d)], hq', ?_⟩,
    Frame.of_eq rfl rfl (Or.inl rfl)⟩
  · unfold Client.give_up_inform Client.notice
    simp only [hx, hd, hpush, bind_ok, s0]
  · rw [← hxv, ← hdv]
    simp [s0, view, output, notice, offers, phase]

/-- `may_fall_back`: the reboot fallback rule of `giveUpClient`. -/
theorem may_fall_back_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) :
    Client.may_fall_back inst cl s = ok (match a.remembered with
      | some l => c.rebootFallback && !DhcpEngineSpec.reached a.now l.expires &&
          !a.rebootRejected
      | none => false) := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  unfold Client.may_fall_back
  cases hr : s.remembered with
  | none => simp [view, hr]
  | some L =>
    simp [view, hr, reached_spec, lease, h.fixed.config.rebootFallback]

/-- A configuration clones to one the spec reads alike. -/
theorem configuration_clone (hf : Faithful cl msg) (fb : List DhcpEngineSpec.Parameter)
    (x : Configuration B) :
    ∃ x', Configuration.Insts.CoreCloneClone.clone cl x = ok x' ∧
      configuration msg fb x' = configuration msg fb x := by
  unfold Configuration.Insts.CoreCloneClone.clone
  cases hs : x.source with
  | none => exact ⟨x, rfl, rfl⟩
  | some m =>
    obtain ⟨b, hb, hbm⟩ := hf m
    refine ⟨{ x with source := some ⟨b, m.reading⟩ }, ?_, ?_⟩
    · simp [Received.Insts.CoreCloneClone.clone, hb,
        fictionet_proto_dhcp.dhcp.Message.Insts.CoreCloneClone.clone]
    · simp only [configuration, hs, hbm]

/-- A lease clones to one the spec reads alike. -/
theorem lease_clone (hf : Faithful cl msg) (fb : List DhcpEngineSpec.Parameter) (L : Lease B) :
    ∃ L', Lease.Insts.CoreCloneClone.clone cl L = ok L' ∧ lease msg fb L' = lease msg fb L := by
  obtain ⟨x, hx, hxv⟩ := configuration_clone (msg := msg) hf fb L.configuration
  refine ⟨{ L with configuration := x }, ?_, ?_⟩
  · simp [Lease.Insts.CoreCloneClone.clone, hx]
  · simp only [lease, hxv]

/-- `fall_back`: BOUND on the remembered lease, announced. -/
theorem fall_back_spec (hf : Faithful cl msg) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hroom : a.outputs.length < c.outputCapacity) {l : DhcpEngineSpec.Lease}
    (hl : a.remembered = some l) :
    ∃ s', Client.fall_back inst cl s = ok s' ∧
      Related msg c s' { a with
        phase := .bound
        lease := some l
        nextAt := none
        outputs := a.outputs ++ [.notice (.initialized l.configuration)] } ∧
      Frame msg c s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨L, hL, rfl⟩ : ∃ L, s.remembered = some L ∧
      l = lease msg (s.config.fallback.val.map parameter) L := by
    cases hsr : s.remembered with
    | none => simp [view, hsr] at hl
    | some L => exact ⟨L, rfl, by simpa [view, hsr] using hl.symm⟩
  obtain ⟨L', hL', hL'v⟩ := lease_clone (msg := msg) hf (s.config.fallback.val.map parameter) L
  obtain ⟨x, hx, hxv⟩ := configuration_clone (msg := msg) hf
    (s.config.fallback.val.map parameter) L'.configuration
  let s0 : Client B OFFERS OUT := { s with next_at := none, phase := Phase.Bound }
  obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl) s0 xs hq hlen
    (Output.Notice (Notice.Initialized x))
  refine ⟨{ s0 with outputs := q, lease := some L' }, ?_, ⟨h.fixed, h.rows,
    xs ++ [Output.Notice (Notice.Initialized x)], hq', ?_⟩,
    Frame.of_eq rfl rfl (Or.inl rfl)⟩
  · unfold Client.fall_back Client.notice
    have hcopy : Client.remembered_copy inst cl s = ok (some L') := by
      unfold Client.remembered_copy
      rw [hL]
      simp [hL']
    simp only [s0] at hpush
    simp only [hcopy, hx, hpush, bind_ok]
    rfl
  · have hc : (lease msg (s.config.fallback.val.map parameter) L).configuration =
        configuration msg (s.config.fallback.val.map parameter) x := by
      rw [hxv, ← hL'v]
      rfl
    rw [hc, ← hL'v]
    simp [s0, view, output, notice, offers, phase]

/-- `give_up` is `giveUpClient`. -/
theorem give_up_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hw : Within a) (hroom : a.outputs.length < c.outputCapacity) :
    ∃ s', Client.give_up inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.giveUpClient c r a) ∧ Frame msg c s s' := by
  have hfail := fail_spec (inst := inst) (cl := cl) (einst := einst) (e := e) he h hw hroom
  have hm := may_fall_back_spec (inst := inst) (cl := cl) h
  obtain ⟨xs, hq, rfl⟩ := h.queue
  unfold Client.give_up DhcpEngineSpec.giveUpClient
  cases hp : s.phase <;> simp only [view, phase, hp] at hfail ⊢
  all_goals try
    (simp (config := {decide := true}) only [↓reduceIte]; exact hfail)
  case Informing =>
    obtain ⟨s', hs', hr', hfr⟩ := give_up_inform_spec (inst := inst) (cl := cl) h hroom
    refine ⟨s', hs', ?_, hfr⟩
    simpa [view, phase, hp] using hr'
  case Rebooting =>
    rw [hm]
    cases hrem : s.remembered with
    | none =>
      simp only [view, hrem, Option.map_none]
      simpa [view, hp, phase, hrem] using hfail
    | some L =>
      have hl : (view msg s xs).remembered =
          some (lease msg (s.config.fallback.val.map parameter) L) := by
        simp [view, hrem]
      by_cases hc : (c.rebootFallback &&
          !DhcpEngineSpec.reached (view msg s xs).now
            (lease msg (s.config.fallback.val.map parameter) L).expires &&
          !(view msg s xs).rebootRejected) = true
      · obtain ⟨s', hs', hr', hfr⟩ := fall_back_spec (inst := inst) hf h hroom hl
        refine ⟨s', ?_, ?_, hfr⟩
        · simp only [hl, hc, bind_ok, ↓reduceIte]
          exact hs'
        · simp only [view, hrem, Option.map_some] at hc ⊢
          simp only [hc, ↓reduceIte]
          simpa [view, hp, phase, hrem] using hr'
      · simp only [Bool.not_eq_true] at hc
        obtain ⟨s', hs', hr', hfr⟩ := hfail
        refine ⟨s', ?_, ?_, hfr⟩
        · simp only [hl, hc, bind_ok, Bool.false_eq_true, ↓reduceIte]
          exact hs'
        · simp only [view, hrem, Option.map_some] at hc ⊢
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          simpa [view, hp, phase, hrem] using hr'

end Client

end DhcpClient

#print axioms DhcpClient.defaults_spec
#print axioms DhcpClient.give_up_spec
