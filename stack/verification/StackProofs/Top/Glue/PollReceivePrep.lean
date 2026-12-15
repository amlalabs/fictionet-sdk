import Library
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Effect.Stack.SyncLinkDue
import FictionetStack.Groups.Stack_clamped_now
import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.Stack_set_acquiring4
import FictionetStack.Groups.iface_InterfaceOf_finish_frame_cycle

/-! Time clamping, route configuration, IPv6 cache sync, IPv4 acquisition
framing, and top-level poll dispatch over the typed poll relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section AdvanceTime

/-- Whole non-negative milliseconds corresponding to a signed microsecond
timestamp, matching `facade.micros_to_ms`. -/
def microsToMsVal (micros : I64) : Nat :=
  if micros.val < 0 then 0 else micros.val.toNat / 1000

/-- `facade.micros_to_ms` always succeeds with value `microsToMsVal micros`
bounded by `facade.MAX_INSTANT_MS`. -/
theorem micros_to_ms_spec (micros : I64) :
    ∃ ms, facade.micros_to_ms micros = ok ms ∧
      ms.val = microsToMsVal micros ∧ ms ≤ facade.MAX_INSTANT_MS := by
  unfold facade.micros_to_ms microsToMsVal facade.MAX_INSTANT_MS
  by_cases hneg : micros < 0#i64
  · have hlt : micros.val < 0 := hneg
    refine ⟨0#u64, by simp [hneg], by rw [ite_eq_left hlt]; rfl, by decide⟩
  · have hge : ¬ (micros.val < 0) := hneg
    have hnn : 0 ≤ micros.val := by omega
    simp only [hneg, ↓reduceIte, lift, Std.bind_ok]
    have hcast : ((IScalar.hcast .U64 micros).val : Int) = micros.val := by
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt hnn (by scalar_tac)]
      omega
    obtain ⟨q, hq, hqVal⟩ := Library.ok_of_spec
      (U64.div_spec (x := IScalar.hcast .U64 micros) (y := 1000#u64) (by decide))
    refine ⟨q, hq, ?_, ?_⟩
    · rw [ite_eq_right hge, hqVal]
      have hnat : (IScalar.hcast .U64 micros).val = micros.val.toNat := by omega
      rw [hnat]
      rfl
    · show q.val ≤ 9223372036854775
      rw [hqVal]
      have hnat : (IScalar.hcast .U64 micros).val = micros.val.toNat := by omega
      rw [hnat]
      have h1000 : (1000#u64 : U64).val = 1000 := rfl
      rw [h1000]
      scalar_tac

/-- `facade.ms_to_micros` always succeeds, and for `ms ≤ MAX_INSTANT_MS`
yields `ms * 1000` whose `micros_to_ms` round-trips back to `ms`. -/
theorem ms_to_micros_spec (ms : U64) :
    ∃ us, facade.ms_to_micros ms = ok us ∧
      (ms ≤ facade.MAX_INSTANT_MS → us.val = (ms.val : Int) * 1000 ∧
        facade.micros_to_ms us = ok ms) := by
  unfold facade.ms_to_micros facade.MAX_INSTANT_MS
  by_cases hgt : ms > 9223372036854775#u64
  · refine ⟨facade.MAX_INSTANT_MICROS, by simp [hgt], fun hle => ?_⟩
    have : ms.val > 9223372036854775 := hgt
    have : ms.val ≤ 9223372036854775 := hle
    omega
  · simp only [hgt, ↓reduceIte, lift, Std.bind_ok]
    have hle : ms.val ≤ 9223372036854775 := by scalar_tac
    have hcast : (UScalar.hcast .I64 ms).val = (ms.val : Int) := by
      have h := UScalar.hcast_inBounds_spec .I64 ms (by scalar_tac)
      simpa [lift] using h
    obtain ⟨us, hus, husVal⟩ := Library.ok_of_spec
      (I64.mul_spec (x := UScalar.hcast .I64 ms) (y := 1000#i64)
        (by rw [hcast]; scalar_tac) (by rw [hcast]; scalar_tac))
    refine ⟨us, hus, fun _ => ?_⟩
    have husEq : us.val = (ms.val : Int) * 1000 := by
      rw [husVal, hcast]
      rfl
    obtain ⟨ms', hms', hval, _⟩ := micros_to_ms_spec us
    refine ⟨husEq, ?_⟩
    have heq : ms' = ms := UScalar.eq_of_val_eq (by
      rw [hval]
      unfold microsToMsVal
      rw [husEq]
      have hnn : ¬ ((ms.val : Int) * 1000 < 0) := by omega
      rw [ite_eq_right hnn]
      omega)
    rwa [heq] at hms'

/-- `facade.clamp_micros` always succeeds, computes `max last_now_ms (micros_to_ms raw_micros)`,
and preserves both monotonicity and the microsecond-to-millisecond clock invariant. -/
theorem clamp_micros_spec (prev_micros : I64) (last_now_ms : U64) (raw_micros : I64) :
    ∃ clamped, facade.clamp_micros prev_micros last_now_ms raw_micros = ok clamped ∧
      clamped.ms.val = max last_now_ms.val (microsToMsVal raw_micros) ∧
      clamped.ms_advanced = decide (last_now_ms.val < microsToMsVal raw_micros) ∧
      (last_now_ms ≤ facade.MAX_INSTANT_MS →
        facade.micros_to_ms prev_micros = ok last_now_ms →
        prev_micros.val ≤ clamped.micros.val ∧
        clamped.ms ≤ facade.MAX_INSTANT_MS ∧
        facade.micros_to_ms clamped.micros = ok clamped.ms) := by
  obtain ⟨raw_ms, hraw, hrawVal, hrawMax⟩ := micros_to_ms_spec raw_micros
  unfold facade.clamp_micros
  rw [hraw, Std.bind_ok]
  by_cases hgt : raw_ms > last_now_ms
  · have hgtVal : last_now_ms.val < raw_ms.val := hgt
    refine ⟨{ micros := raw_micros, ms := raw_ms, ms_advanced := true }, by rw [ite_eq_left hgt],
      by dsimp only; omega, by dsimp only; simp [← hrawVal, hgtVal], fun _ hprev => ?_⟩
    obtain ⟨pm, hpm, hpmVal, _⟩ := micros_to_ms_spec prev_micros
    rw [hprev, ok.injEq] at hpm
    subst pm
    refine ⟨?_, hrawMax, hraw⟩
    dsimp only
    unfold microsToMsVal at hrawVal hpmVal
    split at hrawVal
    · omega
    · split at hpmVal
      · omega
      · have hltNat : prev_micros.val.toNat < raw_micros.val.toNat := by omega
        omega
  · rw [ite_eq_right hgt]
    have hleVal : raw_ms.val ≤ last_now_ms.val := by scalar_tac
    by_cases heq : raw_ms = last_now_ms
    · rw [ite_eq_left heq]
      by_cases hlt : raw_micros < prev_micros
      · refine ⟨{ micros := prev_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_left hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax hprev => ⟨le_refl _, hmax, hprev⟩⟩
      · refine ⟨{ micros := raw_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_right hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax _ => ⟨by scalar_tac, hmax, by rwa [heq] at hraw⟩⟩
    · rw [ite_eq_right heq]
      obtain ⟨floor, hfl, hflSpec⟩ := ms_to_micros_spec last_now_ms
      rw [hfl, Std.bind_ok]
      by_cases hlt : floor < prev_micros
      · refine ⟨{ micros := prev_micros, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_left hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax hprev => ⟨le_refl _, hmax, hprev⟩⟩
      · refine ⟨{ micros := floor, ms := last_now_ms, ms_advanced := false },
          by rw [ite_eq_right hlt], by dsimp only; omega,
          by dsimp only; rw [← hrawVal]; simp; omega,
          fun hmax _ => ⟨by scalar_tac, hmax, (hflSpec hmax).2⟩⟩

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- `InterfaceOf.advance_time` always succeeds, is a pure stutter on
`Poll.Related` (framed via `Related.frame related id rfl`), monotonically
advances `stack.last_now`, and preserves the microsecond/millisecond clock
invariant. -/
theorem advance_time_related
    (self : iface.InterfaceOf R MB) (timestamp : time.Instant)
    (sockets : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (related : Related self sockets control joined) :
    ∃ eff self',
      iface.InterfaceOf.advance_time self timestamp = ok (eff, self') ∧
      self'.now = eff ∧
      self'.changed = self.changed ∧
      self'.cx = self.cx ∧
      self'.stack = { self.stack with last_now := self'.stack.last_now } ∧
      self.stack.last_now.val ≤ self'.stack.last_now.val ∧
      (microsToMsVal self.now.micros ≤ self.stack.last_now.val →
        self'.stack.last_now.val = max self.stack.last_now.val (microsToMsVal timestamp.micros)) ∧
      (self.stack.last_now ≤ facade.MAX_INSTANT_MS →
        facade.micros_to_ms self.now.micros = ok self.stack.last_now →
        self.now.micros.val ≤ eff.micros.val ∧
        self'.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
        facade.micros_to_ms eff.micros = ok self'.stack.last_now) ∧
      Related self' sockets control joined := by
  unfold iface.InterfaceOf.advance_time time.Instant.total_micros Stack.impl.last_now
    time.Instant.from_micros
  simp only [Std.bind_ok]
  by_cases hsame : timestamp.micros = self.now.micros
  · refine ⟨timestamp, self, by rw [ite_eq_left hsame], ?_, rfl, rfl, rfl, le_refl _,
      fun hle => by rw [hsame]; omega,
      fun hmax hprev => ⟨by rw [hsame], hmax, by rw [hsame]; exact hprev⟩,
      Related.frame related id rfl⟩
    cases timestamp; cases hnow : self.now; simp only [hnow] at hsame; subst hsame; rfl
  · rw [ite_eq_right hsame]
    obtain ⟨clamped, hclamp, hmsVal, hadv, hinv⟩ :=
      clamp_micros_spec self.now.micros self.stack.last_now timestamp.micros
    rw [hclamp, Std.bind_ok]
    have hstack :
        (if clamped.ms_advanced
          then do
            let (_, s1) ← Stack.advance_clock self.stack clamped.ms
            ok s1
          else ok self.stack) =
        ok { self.stack with last_now := clamped.ms } := by
      cases h : clamped.ms_advanced with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq]
        have hle : microsToMsVal timestamp.micros ≤ self.stack.last_now.val := by
          rw [h] at hadv
          have := (decide_eq_false_iff_not.mp hadv.symm)
          omega
        have heq : clamped.ms = self.stack.last_now := UScalar.eq_of_val_eq (by omega)
        rw [heq]
      | true =>
        simp only [↓reduceIte]
        unfold Stack.advance_clock Stack.clamped_now
        have hnotLt : ¬ (clamped.ms < self.stack.last_now) := by
          show ¬ (clamped.ms.val < self.stack.last_now.val)
          omega
        simp only [hnotLt, ↓reduceIte, Std.bind_ok]
        rfl
    rw [hstack, Std.bind_ok]
    refine ⟨{ micros := clamped.micros },
      { self with now := { micros := clamped.micros }, stack := { self.stack with last_now := clamped.ms } },
      rfl, rfl, rfl, rfl, rfl, by dsimp only; omega, fun _ => hmsVal, hinv, Related.frame related id rfl⟩

end AdvanceTime

section SyncAndRoutes

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- `Stack.copied` preserves Link, IP, turn, clock, and `link_due`, and clears
`AUX_GEN_BIT` in `config_gen`. -/
theorem copied_preserves_layers {s s' : Stack R MB} (h : Stack.copied s = ok s') :
    s'.link = s.link ∧ s'.ip = s.ip ∧ s'.turn = s.turn ∧
    s'.last_now = s.last_now ∧ s'.link_due = s.link_due ∧
    facade.has_aux_flag s'.config_gen = ok false := by
  unfold Stack.copied at h
  obtain ⟨c, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨p, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨a, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s4, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s6, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨base, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨gw4, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i2, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i3, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i4, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i5, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i6, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i7, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i8, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i9, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i10, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨extra, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i11, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i12, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨i13, hi13, h⟩ := Library.bind_ok_inv h
  obtain ⟨i14, hi14, h⟩ := Library.bind_ok_inv h
  obtain ⟨i15, hi15, h⟩ := Library.bind_ok_inv h
  obtain rfl := Library.ok_inj h
  rw [aux_gen_bit_ok, ok.injEq] at hi13
  subst hi13
  simp only [lift, ok.injEq] at hi14 hi15
  subst hi14 hi15
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact has_aux_flag_mask_aux i12

/-- `Stack.sync6` is a pure stutter on `Poll.Related`, keeps `last_now`,
`link_due`, and `turn`, and produces a clean `config_gen` whenever it reports
a change. -/
theorem sync6_related
    (self : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {changed : Bool} {s' : Stack R MB} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (hsync : Stack.sync6 self.stack = ok (changed, s'))
    (related : Related self ss control joined) :
    s'.link = self.stack.link ∧ s'.ip = self.stack.ip ∧ s'.turn = self.stack.turn ∧
    s'.last_now = self.stack.last_now ∧ s'.link_due = self.stack.link_due ∧
    (changed = true → facade.has_aux_flag s'.config_gen = ok false) ∧
    Related { self with stack := s' } ss control joined := by
  unfold Stack.sync6 at hsync
  obtain ⟨c, _, hsync⟩ := Library.bind_ok_inv hsync
  by_cases hsame : c.changes = self.stack.generation
  · rw [ite_eq_left hsame, ok.injEq, Prod.mk.injEq] at hsync
    obtain ⟨rfl, rfl⟩ := hsync
    exact ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), Related.frame related id rfl⟩
  · rw [ite_eq_right hsame] at hsync
    obtain ⟨s1, hcop, hsync⟩ := Library.bind_ok_inv hsync
    rw [ok.injEq, Prod.mk.injEq] at hsync
    obtain ⟨rfl, rfl⟩ := hsync
    obtain ⟨hl, hip, ht, hnow, hdue, haux⟩ := copied_preserves_layers hcop
    refine ⟨hl, hip, ht, hnow, hdue, fun _ => haux,
      Related.frame related id (by simp [joinedView, hl, hip, ht])⟩

/-- Read the stack frame directly from the returned configuration result. -/
theorem stack_configure_return_fields
    {before out : Stack R MB} {applied : Bool}
    {addrs4 : Std.Array fictionet_layer_ip.Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize} {addrs6Len : Usize}
    {routing : Routing}
    (hcfg : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out)) :
    (applied = false → out = before) ∧
      (applied = true →
        out.turn = before.turn ∧ out.last_now = before.last_now ∧
        out.link_due.val = min out.link.due.val out.link.arp_due.val ∧
        facade.has_aux_flag out.config_gen = ok false) := by
  unfold Stack.configure at hcfg
  obtain ⟨len4, _, hcfg⟩ := Library.bind_ok_inv hcfg
  obtain ⟨len6, _, hcfg⟩ := Library.bind_ok_inv hcfg
  obtain ⟨s0, _, hcfg⟩ := Library.bind_ok_inv hcfg
  obtain ⟨s1, _, hcfg⟩ := Library.bind_ok_inv hcfg
  obtain ⟨b, _, hcfg⟩ := Library.bind_ok_inv hcfg
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcfg
    obtain ⟨rfl, rfl⟩ := hcfg
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte] at hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨_, _, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨self1, hcop, hcfg⟩ := Library.bind_ok_inv hcfg
    obtain ⟨self2, hsync, hcfg⟩ := Library.bind_ok_inv hcfg
    simp only [ok.injEq, Prod.mk.injEq] at hcfg
    obtain ⟨rfl, rfl⟩ := hcfg
    obtain ⟨_, _, ht, hnow, _, haux⟩ := copied_preserves_layers hcop
    rw [StackEffect.sync_link_due_eq] at hsync
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    by_cases hlt : self1.link.due < self1.link.arp_due
    · rw [ite_eq_left hlt, ok.injEq] at hsync
      subst hsync
      have hltv : self1.link.due.val < self1.link.arp_due.val := hlt
      exact ⟨ht, hnow, by show self1.link.due.val = min self1.link.due.val self1.link.arp_due.val; omega, haux⟩
    · rw [ite_eq_right hlt, ok.injEq] at hsync
      subst hsync
      have hge : ¬ (self1.link.due.val < self1.link.arp_due.val) := hlt
      exact ⟨ht, hnow, by show self1.link.arp_due.val = min self1.link.due.val self1.link.arp_due.val; omega, haux⟩

/-- `InterfaceOf.routes_due` clears `changed`, applies `Stack.configure`,
frames `Poll.Related` to the configured `(link, ip)` (pure stutter when
`applied = false`), and refreshes `link_due` and clean `config_gen` when
`applied = true`. -/
theorem routes_due_related
    (self : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {applied : Bool} {s' : Stack R MB} {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (hcfg : Stack.configure self.stack self.cx.addressing.v4 self.cx.addressing.n4
      self.cx.addressing.v6 self.cx.addressing.n6 self.cx.addressing.routing = ok (applied, s'))
    (related : Related self ss control joined) :
    iface.InterfaceOf.routes_due self = ok { self with changed := false, stack := s' } ∧
    (applied = false → s' = self.stack) ∧
    (applied = true →
      s'.turn = self.stack.turn ∧ s'.last_now = self.stack.last_now ∧
      s'.link_due.val = min s'.link.due.val s'.link.arp_due.val ∧
      facade.has_aux_flag s'.config_gen = ok false) ∧
    Related { self with changed := false, stack := s' } ss control
      ⟨⟨s'.link, s'.ip, joined.lower.pending⟩,
       ⟨joined.upper.first, joined.upper.first_number, joined.upper.second,
         joined.upper.second_number, s'.turn, joined.upper.holder⟩,
       joined.pending⟩ := by
  have hrun : iface.InterfaceOf.routes_due self = ok { self with changed := false, stack := s' } := by
    unfold iface.InterfaceOf.routes_due
    rw [hcfg, Std.bind_ok]
    rfl
  have hprops := stack_configure_return_fields hcfg
  refine ⟨hrun, hprops.1, hprops.2,
    Related.frame related
      (fun j => ⟨⟨s'.link, s'.ip, j.lower.pending⟩,
        ⟨j.upper.first, j.upper.first_number, j.upper.second,
          j.upper.second_number, s'.turn, j.upper.holder⟩,
        j.pending⟩) rfl⟩

end SyncAndRoutes

section AcquisitionAndDispatch

variable {R MB : Usize}
variable {D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- `Stack.set_acquiring4` updates only `ip.host.acquiring4` (`.OnLink` iff
Ethernet and `acquiring = true`, else `.No`) and frames `Poll.Related`. -/
theorem set_acquiring4_related
    (self : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (acquiring : Bool) {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (related : Related self ss control joined) :
    let mode := match self.stack.link.medium with
      | .Ethernet => if acquiring then fictionet_layer_ip.Acquiring.OnLink else .No
      | .Ip => .No
    let ip' := { self.stack.ip with host := { self.stack.ip.host with acquiring4 := mode } }
    let s' := { self.stack with ip := ip' }
    Stack.set_acquiring4 self.stack acquiring = ok s' ∧
    Related { self with stack := s' } ss control
      ⟨⟨joined.lower.lower, ip', joined.lower.pending⟩, joined.upper, joined.pending⟩ := by
  intro mode ip' s'
  have hrun : Stack.set_acquiring4 self.stack acquiring = ok s' := by
    unfold Stack.set_acquiring4 fictionet_layer_ip.Ip.set_acquiring4
    cases hm : self.stack.link.medium with
    | Ethernet =>
      cases acquiring <;> simp [s', ip', mode, hm]
    | Ip =>
      cases acquiring <;> simp [s', ip', mode, hm]
  exact ⟨hrun, Related.frame related
    (fun j => ⟨⟨j.lower.lower, ip', j.lower.pending⟩, j.upper, j.pending⟩) rfl⟩

/-- Exact step sequencing of `InterfaceOf.acquisition_poll`:
bootstrap sync -> pre-RX `pull_phase` -> second bootstrap sync (`active`) ->
`set_acquiring4 active` -> `receive_frames false true` -> `set_acquiring4 false` ->
post-RX `pull_phase` -> `is_ip_medium` dispatch to `finish_frame_cycle ... received false`. -/
theorem acquisition_poll_order
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self self1 self2 self3 : iface.InterfaceOf R MB)
    (timestamp : time.Instant) (d d1 : D)
    (ss ss1 ss2 ss3 ss4 ss5 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {b0 b1 active received b2 isIp : Bool} {sAcq sReset : Stack R MB}
    (hprep1 : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp self ss = ok (b0, ss1))
    (hpull1 : iface.InterfaceOf.pull_phase tcp udp self ss1 = ok (b1, self1, ss2))
    (hprep2 : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp self1 ss2 = ok (active, ss3))
    (hset1 : Stack.set_acquiring4 self1.stack active = ok sAcq)
    (hrx : iface.ingress.InterfaceOf.receive_frames false true dev tcp udp
      { self1 with stack := sAcq } timestamp d ss3 = ok (received, self2, d1, ss4))
    (hset2 : Stack.set_acquiring4 self2.stack false = ok sReset)
    (hpull2 : iface.InterfaceOf.pull_phase tcp udp { self2 with stack := sReset } ss4 =
      ok (b2, self3, ss5))
    (hmed : Stack.is_ip_medium self3.stack = ok isIp) :
    iface.InterfaceOf.acquisition_poll dev tcp udp self timestamp d ss =
      iface.InterfaceOf.finish_frame_cycle isIp dev tcp udp self3 timestamp d1 ss5 received false := by
  unfold iface.InterfaceOf.acquisition_poll
  simp only [hprep1, hpull1, hprep2, hset1, hrx, hset2, hpull2, hmed,
    Std.bind_ok, uncurry_apply_pair]
  cases isIp <;> rfl

/-- Exact 3-way dispatch of `InterfaceOf.poll_medium` after `advance_time`
and optional `routes_due`. -/
theorem poll_medium_dispatch
    (IS_IP : Bool) (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self self1 self2 : iface.InterfaceOf R MB)
    (timestamp eff : time.Instant) (d : D)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (hadv : iface.InterfaceOf.advance_time self timestamp = ok (eff, self1))
    (hroutes : (if self1.changed then iface.InterfaceOf.routes_due self1 else ok self1) = ok self2) :
    iface.InterfaceOf.poll_medium IS_IP dev tcp udp self timestamp d ss =
      (if ss.config_gen != self2.stack.config_gen
       then do
         let b ← facade.has_aux_flag ss.config_gen
         if b
         then iface.InterfaceOf.acquisition_poll dev tcp udp self2 eff d ss
         else do
           let ss1 ← iface.InterfaceOf.sync_sockets_slow tcp udp self2 ss
           let (received, self3, d1, ss2) ←
             iface.ingress.InterfaceOf.receive_frames IS_IP false dev tcp udp self2 eff d ss1
           let (udp_tx_empty, self4, ss3) ← iface.InterfaceOf.pull_phase tcp udp self3 ss2
           iface.InterfaceOf.finish_frame_cycle IS_IP dev tcp udp self4 eff d1 ss3 received udp_tx_empty
       else do
         let (received, self3, d1, ss1) ←
           iface.ingress.InterfaceOf.receive_frames IS_IP false dev tcp udp self2 eff d ss
         let (udp_tx_empty, self4, ss2) ← iface.InterfaceOf.pull_phase tcp udp self3 ss1
         iface.InterfaceOf.finish_frame_cycle IS_IP dev tcp udp self4 eff d1 ss2 received udp_tx_empty) := by
  unfold iface.InterfaceOf.poll_medium Stack.impl.config_gen
    sockets.upper.SocketSet.has_ipv4_bootstrap
  simp only [hadv, hroutes, Std.bind_ok, uncurry_apply_pair]

/-- Top-level `InterfaceOf.poll` dispatches directly to `poll_medium` on the
link medium. -/
theorem poll_dispatch
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : iface.InterfaceOf R MB) (timestamp : time.Instant) (d : D)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :
    iface.InterfaceOf.poll dev tcp udp self timestamp d ss =
      match self.stack.link.medium with
      | .Ip => iface.InterfaceOf.poll_medium true dev tcp udp self timestamp d ss
      | .Ethernet => iface.InterfaceOf.poll_medium false dev tcp udp self timestamp d ss := by
  unfold iface.InterfaceOf.poll Stack.is_ip_medium
  cases self.stack.link.medium <;> simp

end AcquisitionAndDispatch

#print axioms micros_to_ms_spec
#print axioms ms_to_micros_spec
#print axioms clamp_micros_spec
#print axioms advance_time_related
#print axioms copied_preserves_layers
#print axioms sync6_related
#print axioms routes_due_related
#print axioms set_acquiring4_related
#print axioms acquisition_poll_order
#print axioms poll_medium_dispatch
#print axioms poll_dispatch

end StackGlue.Poll
