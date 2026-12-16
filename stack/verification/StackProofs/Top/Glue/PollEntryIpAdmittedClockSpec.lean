import StackProofs.Top.Glue.PollEntryIpConfiguredCalls
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollLayerLiveHistoryParametric

/-! # Admitted-clock IP specification and ceiling-indexed `Lawful` / `Answers`

Separates IP's clock-free / arbitrary-`now` operations (`kept`, `call`, `pull`,
the `header` decision / `Now` length bounds / `headerRefusal` / `Later` / `Never`,
`want`, `unblocked`, `wake`) from the three native `Host.set_now` operations
(`arrive`, `prepare`, and the `wrap` execution arm inside `header`), which on
live static routes require `s.host.now.val ≤ callTime now`.

Every operation stays the literal unmodified native `StackDriven.Prepare.ipTakes`:
no time-normalized wrapper operation and no extra model events are introduced.
For any fixed poll tick `T` satisfying the native cap `T.val < U64.max` (giving
`callNow T = T` and `callTime T = T.val`), the ceiling-indexed relation
`IpRelAtCeiling Rel T s h := (∃ l, Rel s l h) ∧ s.host.now.val ≤ callTime T`
satisfies the existing `Machines.Calls.Lawful` and `Machines.Calls.Answers` at
`okT := fun now => now = T`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section ClockCeilingHelpers

variable {R MB : Usize}

theorem callTime_eq_val_of_lt_max {T : U64} (hCap : T.val < U64.max) :
    callTime T = T.val := by
  unfold callTime
  exact Nat.min_eq_left (by omega)

theorem callNow_eq_of_lt_max {T : U64} (hCap : T.val < U64.max) :
    callNow T = T := by
  unfold callNow
  simp [hCap]

theorem max_instant_lt_u64_max : facade.MAX_INSTANT_MS.val < U64.max := by
  have hM : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
    simp [facade.MAX_INSTANT_MS]
  have hU : U64.max = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  omega

theorem callTime_eq_val_of_le_max_instant {T : U64} (h : T ≤ facade.MAX_INSTANT_MS) :
    T.val < U64.max ∧ callNow T = T ∧ callTime T = T.val := by
  have hCap : T.val < U64.max := lt_of_le_of_lt h max_instant_lt_u64_max
  exact ⟨hCap, callNow_eq_of_lt_max hCap, callTime_eq_val_of_lt_max hCap⟩

theorem ip_deferred_keeps_now {s s' : StackDriven.IpState R MB} {now : U64}
    (h : (ipTakes R MB).LayerInst.deferred s now = ok s') :
    s'.host.now = s.host.now := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) s now = ok s' at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h <;> (cases Library.ok_inj h; rfl)

theorem ip_api_call_clock_le {s s' : StackDriven.IpState R MB} {now bound : U64}
    {q : RfcFormIpReading.IpCall} {x : RfcFormIpReading.IpAnswer}
    (hcall : (ipApi (ipMem R MB)).call s now q = ok (x, s'))
    (hcur : s.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    s'.host.now.val ≤ bound.val := by
  cases q with
  | maxSizes rq =>
    change (do let sizes ← Ip.max_sizes4 (ipMem R MB) s now rq; ok (.sizes sizes, s)) = ok (x, s') at hcall
    obtain ⟨_, _, hcall⟩ := Library.bind_ok_inv hcall
    cases (Library.ok_pair_inj hcall).2
    exact hcur
  | pathTooBig report =>
    change (do let written ← Ip.path_too_big (ipMem R MB) s now report; ok (.taken, written)) = ok (x, s') at hcall
    obtain ⟨w, hptb, hcall⟩ := Library.bind_ok_inv hcall
    cases (Library.ok_pair_inj hcall).2
    exact ip_path_too_big_clock_le hptb hcur hnow
  | acquiring _ =>
    simp [ipApi, IpLayerTop.ipTransportApi] at hcall

end ClockCeilingHelpers

/-! ## Section 1: Admitted-clock IP contract and `IpEvolvedRel` constructor -/

/-- An optional condition on the IP state for replaying the protocol result
of the native header decision. -/
def IpHeaderGuard {R MB : Usize} (guard : Option (StackDriven.IpState R MB → Prop))
    (s : StackDriven.IpState R MB) (clause : Prop) : Prop :=
  match guard with
  | none => clause
  | some ready => ready s → clause

theorem IpHeaderGuard.map {R MB : Usize}
    {guard : Option (StackDriven.IpState R MB → Prop)} {s : StackDriven.IpState R MB}
    {before after : Prop} (imp : before → after) (h : IpHeaderGuard guard s before) :
    IpHeaderGuard guard s after := by
  cases guard with
  | none => exact imp h
  | some ready => exact fun sat => imp (h sat)

/-- Admitted-clock RFC specification for the native IP layer (`ipTakes R MB`).

Keeps `kept`, `call`, `pull`, the clock-free `header` decision (`Now` length bounds,
`headerRefusal`, `Later` busy/wake, `Never`), `want`, `unblocked`, and `wake`
unconditional for arbitrary `now`. Guards ONLY the three native `Host.set_now`
operations (`arriveAt`, `prepareAt`, and the `wrap` execution arm inside `header`)
by `s.host.now.val ≤ callTime now`. -/
structure IpAdmittedClockSpec (R MB : Usize) {E B U W D : Type}
    (r : Rfc E B U W D) (rd : PollIpReading B U W D) (bound : Nat)
    (back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop)
    (backUp : PollIpRefusal → PollIpUp → Prop)
    (Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop)
    (sized : IpSend U32 Unit → Nat → Prop)
    (sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop)
    (allowLowerWait : Bool := true)
    (arrivalEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop) := none)
    (headerReady : Option (StackDriven.IpState R MB → Prop) := none) : Prop where
  kept : ∀ {s l h}, Rel s l h → Kept r rd l h
  arriveAt : ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
    Rel s l h → s.host.now.val ≤ callTime now →
    withArrivalEvidence arrivalEvidence b
      (∃ a s', (ipTakes R MB).arrive s now b = ok (a, s') ∧ Hands back b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen (ipTakes R MB) r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now) ∧
          r.controlOnly l (rd.below (downs h) (.record b)) ∧
          ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
            r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))
  call : ∀ {s l h} (now : U64) (q : RfcFormIpReading.IpCall),
    (ipApi (ipMem R MB)).admits s q → Rel s l h →
    ∃ x s' es, (ipApi (ipMem R MB)).call s now q = ok (x, s') ∧
      Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
  pull : ∀ {s l h} (now : U64), Rel s l h →
    ∃ p s' es, (ipTakes R MB).pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, backUp why x → ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)
  headerDecision : ∀ {s l h} (rq : IpSend U32 Unit), Rel s l h →
    ∃ o prepared, (ipTakes R MB).LayerInst.header s rq = ok (o, prepared) ∧
      Rel prepared l h ∧ (ipTakes R MB).LayerInst.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound)
  /-- Clock-free `header` decision (`Now` length bounds, `headerRefusal`, `Later`, `Never`);
  ONLY the `wrap` execution arm requires `prepared.host.now.val ≤ callTime now`. -/
  header : ∀ {s l h} (rq : IpSend U32 Unit), Rel s l h → IpHeaderGuard headerReady s (∃ o prepared,
    (ipTakes R MB).LayerInst.header s rq = ok (o, prepared) ∧ Rel prepared l h ∧
    (ipTakes R MB).LayerInst.header prepared rq = ok (o, prepared) ∧
    (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
      (∀ (now : U64), prepared.host.now.val ≤ callTime now →
        ∀ (out : Slice U8), hd.len.val ≤ out.length → sized rq (out.length - hd.len.val) →
        ∃ s' out' es, (ipTakes R MB).LayerInst.wrap prepared now rq out = ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          sizedDown hd.requested (pad hd.least.val out'.val).length ∧
          Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
      ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool),
        ∃ g, headerRefusal (ipTakes R MB).LayerInst prepared hd.len selected f = ok g ∧
          ∀ now : U64, ∃ es,
            Rel prepared (l ++ es) (h ++ [.above (.request rq),
              .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    (o = .Later → ∀ (now : U64) s', (ipTakes R MB).LayerInst.want prepared now rq = ok s' →
      ((∃ s₀, (ipTakes R MB).LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, (ipTakes R MB).LayerInst.header s' rq = ok (.Later, waiting)) →
      Busy (ipTakes R MB) s' now ∧ ∀ s'', (ipTakes R MB).LayerInst.prepare s' now = ok (none, s'') →
        ∃ w, (ipTakes R MB).LayerInst.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ now : U64, ∃ es,
      Rel prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))
  want : ∀ {s l h} (now : U64) (rq : IpSend U32 Unit), Rel s l h → ∃ s' es,
    (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
    Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
  prepareAt : ∀ {s l h} (now : U64), Rel s l h → s.host.now.val ≤ callTime now →
    ∃ o s' es, (ipTakes R MB).LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', (ipTakes R MB).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', (ipTakes R MB).LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', (ipTakes R MB).LayerInst.deferred s' now = ok s'' ∧
          DeferredThen r rd Rel s'' (l ++ es) es' h hd.requested now ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', (ipTakes R MB).pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, (ipTakes R MB).LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, (ipTakes R MB).LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd allowLowerWait (ipTakes R MB) s' (r.Finished (l ++ es))))
  unblocked : ∀ {s l h}, Rel s l h → ∃ s', (ipTakes R MB).LayerInst.unblocked s = ok s' ∧ Rel s' l h
  wake : ∀ {s l h}, Rel s l h → ∃ w : U64, (ipTakes R MB).LayerInst.wake s = ok w ∧
    (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)

section SpecProjections

variable {R MB : Usize} {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 Unit → Nat → Prop}
variable {sizedDown : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}

/-- Explicit clock-free `header` decision projection: returns the decision,
preserved state, idempotence, and `.Now` header bounds with no clock premise. -/
theorem IpAdmittedClockSpec.header_decision
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev headerGuard)
    {s l h} (rq : IpSend U32 Unit) (rel : Rel s l h) :
    ∃ o prepared, (ipTakes R MB).LayerInst.header s rq = ok (o, prepared) ∧
      Rel prepared l h ∧ (ipTakes R MB).LayerInst.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound) :=
  spec.headerDecision rq rel

/-- Explicit admitted-clock `wrap` projection: executes native `Ip.wrap` given a
`.Now` header and `prepared.host.now.val ≤ callTime now`. -/
theorem IpAdmittedClockSpec.wrap_at
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev)
    {s prepared : StackDriven.IpState R MB} {l h} {rq : IpSend U32 Unit}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (rel : Rel s l h)
    (hhdr : (ipTakes R MB).LayerInst.header s rq = ok (.Now hd, prepared))
    (now : U64) (hclock : prepared.host.now.val ≤ callTime now)
    (out : Slice U8) (hfit : hd.len.val ≤ out.length) (hsz : sized rq (out.length - hd.len.val)) :
    ∃ s' out' es, (ipTakes R MB).LayerInst.wrap prepared now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      sizedDown hd.requested (pad hd.least.val out'.val).length ∧
      Rel s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
        .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, p, h1, _, _, hnow, _, _⟩ := spec.header rq rel
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (h1.symm.trans hhdr)
  exact (hnow hd rfl).2.2.1 now hclock out hfit hsz

/-- Honest conversion from any full unguarded `MeetsRfc` to `IpAdmittedClockSpec`:
simply ignores the extra clock premise without claiming any native clock invariant
absent from `MeetsRfc`. -/
theorem IpAdmittedClockSpec.of_meetsRfc
    (hm : MeetsRfc (ipTakes R MB) (ipApi (ipMem R MB)) r rd bound back backUp Rel
      sized sizedDown al ev) :
    IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev where
  kept := hm.kept
  arriveAt := fun now b rel _ => hm.arrive now b rel
  call := hm.call
  pull := hm.pull
  headerDecision := fun rq rel => by
    obtain ⟨o, prepared, ran, reached, stable, onNow, _, _⟩ := hm.header rq rel
    exact ⟨o, prepared, ran, reached, stable, fun hd isNow => ⟨(onNow hd isNow).1, (onNow hd isNow).2.1⟩⟩
  header := fun rq rel => by
    obtain ⟨o, p, h1, h2, h3, h4, h5, h6⟩ := hm.header rq rel
    refine ⟨o, p, h1, h2, h3, fun hd ho => ?_, h5, h6⟩
    obtain ⟨hb1, hb2, hwrap, href⟩ := h4 hd ho
    exact ⟨hb1, hb2, fun now _ out hfit hsz => hwrap now out hfit hsz, href⟩
  want := hm.want
  prepareAt := fun now rel _ => hm.prepare now rel
  unblocked := hm.unblocked
  wake := hm.wake

/-- Direct `IpAdmittedClockSpec` constructor on `IpEvolvedRel`, combining the
unconditional `kept`/`call`/`pull`/`want`/`unblocked`/`wake` laws from
`PollEntryIpConfiguredCalls` with clock-guarded arrival, wrap, and prepare hooks.
Leaves the unguarded `ipEvolvedRel_meets_rfc` packager untouched. -/
theorem ipEvolvedRel_admittedClockSpec
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : FictionetSpec.Ip.Host.Whole.Six) (ctor : FictionetSpec.Ip.Host.Whole.State → Prop)
    (arriveHook : ∀ {s l h} (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)),
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      let m := ipTakes R MB
      let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
            ∃ s'' es', m.refused s' now why = ok s'' ∧
              Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
          r.controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
          ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
            r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))
    (headerHook : ∀ {s l h} (rq : IpSend U32 Unit),
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      let m := ipTakes R MB
      let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ o s', m.LayerInst.header s rq = ok (o, s') ∧
        Rel s' l h ∧ m.LayerInst.header s' rq = ok (o, s') ∧
        (∀ hd, o = .Now hd →
          hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen ∧
          (∀ (now : U64), s'.host.now.val ≤ callTime now →
            ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
            ∃ s'' out' es, m.LayerInst.wrap s' now rq out = ok (s'', out') ∧
              out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
              (pad hd.least.val out'.val).length = hd.requested.bytes.val ∧
              Rel s'' (l ++ es)
                (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                       .down (.unit hd.requested (pad hd.least.val out'.val))]) ∧
              r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
          ∀ f selected, ∃ g, headerRefusal m.LayerInst s' hd.len selected f = ok g ∧
            ∀ now : U64, ∃ es,
              Rel s' (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
              r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
        (o = .Later → ∀ (now : U64) s'', m.LayerInst.want s' now rq = ok s'' →
          ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
            ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
          Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
            ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max) ∧
        (∀ f, o = .Never f → ∀ now : U64, ∃ es,
          Rel s' (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))
    (headerTotal : ∀ {c e4 e6 r4 r6 now4 now6 s q} (rq : IpSend U32 Unit),
      IpEvolvedInv c e4 e6 r4 r6 now4 now6 s q →
      ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o)
    (prepareHook : ∀ {s l h} (now : U64),
      IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      s.host.now.val ≤ callTime now →
      let m := ipTakes R MB
      let r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
      let Rel := IpEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
      ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
        Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
        (∀ hd, o = some hd →
          hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.len.val = hd.requested.bytes.val ∧
          OnTime r l es (r.clock l now) (r.clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
              out'.length = hd.len.val ∧
              Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∀ f, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          ∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
            DeferredThen r RfcFormIpReading.ipReading Rel s'' (l ++ es) es' h hd.requested now ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
          ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
            (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
              ¬ r.Due (l ++ es) (r.clock l now)) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
              r.Recoverable (l ++ es) (r.latest (l ++ es)) →
                QuietEnd true m s' (r.Finished (l ++ es))))) :
    IpAdmittedClockSpec R MB (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none where
  kept := fun rel => rel.kept
  arriveAt := fun now b rel hclk => arriveHook now b rel hclk
  call := fun now q adm rel => ipEvolvedRel_call_spec now q rel adm
  pull := fun now rel => ipEvolvedRel_pull_spec now rel
  headerDecision := fun rq rel => by
    obtain ⟨o, prepared, ran, reached, stable, onNow, _, _⟩ := headerHook rq rel
    exact ⟨o, prepared, ran, reached, stable, fun hd isNow => ⟨(onNow hd isNow).1, (onNow hd isNow).2.1⟩⟩
  header := fun rq rel => headerHook rq rel
  want := fun now rq rel => ipEvolvedRel_want_spec headerTotal now rq rel
  prepareAt := fun now rel hclk => prepareHook now rel hclk
  unblocked := fun rel => ipEvolvedRel_unblocked_spec rel
  wake := fun rel => ipEvolvedRel_wake_spec rel

/-! ## Section 2: Ceiling-indexed IP relation and instantiated `Lawful` / `Answers` -/

/-- Ceiling-indexed IP relation for a fixed poll tick `T`: carries the existential
RFC log together with `s.host.now.val ≤ callTime T`. -/
def IpRelAtCeiling (Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop)
    (T : U64) (s : StackDriven.IpState R MB) (h : List PollIpEv) : Prop :=
  (∃ l, Rel s l h) ∧ s.host.now.val ≤ callTime T

private theorem heldThen_on_at_ceiling
    {s : StackDriven.IpState R MB} {l : List E} {h : List PollIpEv} {T : U64}
    (hCap : T.val < U64.max) (hclk : s.host.now.val ≤ callTime T)
    (k : HeldThen (ipTakes R MB) r backUp Rel s l h T) :
    HeldOn (ipTakes R MB) backUp (IpRelAtCeiling Rel T) s h T := by
  have hT : callTime T = T.val := callTime_eq_val_of_lt_max hCap
  have hsT : s.host.now.val ≤ T.val := hT ▸ hclk
  refine ⟨?_, ?_⟩
  · obtain ⟨s', es, e, r', -⟩ := k.drop
    exact ⟨s', e, ⟨_, r'⟩, hT.symm ▸ ip_release_clock_le e hsT le_rfl⟩
  · obtain ⟨o, e, ko⟩ := k.held
    refine ⟨o, e, fun x hx => ?_⟩
    obtain ⟨⟨s', es, e', r', -⟩, kr⟩ := ko x hx
    refine ⟨⟨s', e', ⟨_, r'⟩, hT.symm ▸ ip_release_clock_le e' hsT le_rfl⟩, fun why hw => ?_⟩
    obtain ⟨k', ek, s'', es', er, r'', -⟩ := kr why hw
    exact ⟨k', ek, s'', er, ⟨_, r''⟩, hT.symm ▸ ip_release_clock_le er hsT le_rfl⟩

/-- Native IP prefix operations at the clock ceiling. The full header
protocol is reserved for the reached egress state. -/
theorem IpAdmittedClockSpec.lawfulAtWithoutHeader
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev headerGuard)
    (T : U64) (hCap : T.val < U64.max) :
    Lawful (ipTakes R MB) (ipApi (ipMem R MB)) bound back backUp (IpRelAtCeiling Rel T)
      sized sizedDown (fun now => now = T) (fun _ _ => False) (evidenceOk ev) (some (fun _ => False)) := by
  have hT : callTime T = T.val := callTime_eq_val_of_lt_max hCap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro s h now hnow b okb ⟨⟨l, rel⟩, hclk⟩
    subst now
    obtain ⟨a, s', e, hb, k⟩ := withArrivalEvidence_apply okb (spec.arriveAt T b rel hclk)
    have hclk' : s'.host.now.val ≤ callTime T := hT.symm ▸ ip_arrive_clock_le e (hT ▸ hclk) le_rfl
    refine ⟨a, s', e, hb, ?_⟩
    rcases k with ⟨es, r', -, -, hk, -⟩ | ⟨da, -, -, es, r', -⟩
    · refine Or.inl ⟨[], fun hne => ⟨⟨_, by simpa using r' hne⟩, hclk'⟩, fun ha => ?_⟩
      have hOn := heldThen_on_at_ceiling hCap hclk' (hk ha)
      subst ha
      simpa [answer] using hOn
    · exact Or.inr ⟨da, ⟨_, r'⟩, hclk'⟩
  · rintro s h now hnow ⟨⟨l, rel⟩, hclk⟩
    subst now
    obtain ⟨p, s', es, e, r', -⟩ := spec.pull T rel
    have hps := IpLayerSend.pull_spec (ipMem R MB) s T
    obtain ⟨_, hseq⟩ := Library.ok_pair_inj (hps.symm.trans e)
    exact ⟨p, s', e, ⟨_, r'⟩, hseq ▸ hclk⟩
  · rintro s h now hnow q adm ⟨⟨l, rel⟩, hclk⟩
    subst now
    obtain ⟨x, s', es, e, r', -⟩ := spec.call T q adm rel
    exact ⟨x, s', e, ⟨_, r'⟩, hT.symm ▸ ip_api_call_clock_le e (hT ▸ hclk) le_rfl⟩
  · exact fun _ _ impossible => impossible.elim
  · rintro s h now hnow rq ⟨⟨l, rel⟩, hclk⟩
    subst now
    obtain ⟨s', es, e, r', -⟩ := spec.want T rq rel
    exact ⟨s', e, ⟨_, r'⟩, by rw [ip_want_keeps_now e]; exact hclk⟩
  · rintro s h now hnow ⟨⟨l, rel⟩, hclk⟩
    subst now
    obtain ⟨o, s', es, e, r', -, k, -⟩ := spec.prepareAt T rel hclk
    have hclk' : s'.host.now.val ≤ callTime T :=
      hT.symm ▸ ip_prepare_clock_le e (hT ▸ hclk) le_rfl
    refine ⟨o, s', h, e, .refl h, ⟨⟨_, r'⟩, hclk'⟩, fun hd ho => ?_⟩
    obtain ⟨bd, sd, -, kemit, ku, kd⟩ := k hd ho
    refine ⟨bd, sd, fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨s'', out', es', ee, l', r'', -⟩ := kemit out hl
      exact ⟨s'', out', ee, l', ⟨_, r''⟩, hT.symm ▸ ip_emit_clock_le ee (hT ▸ hclk') le_rfl⟩
    · obtain ⟨s'', es', eu, r'', -⟩ := ku f
      have hEq : s''.host.now = s'.host.now := ip_unsent_keeps_now (now := T) (why := f) eu
      exact ⟨s'', eu, ⟨_, r''⟩, by rw [hEq]; exact hclk'⟩
    · obtain ⟨s'', es', ed, ⟨r'', -⟩, -⟩ := kd
      exact ⟨s'', ed, ⟨_, r''⟩, by rw [ip_deferred_keeps_now ed]; exact hclk'⟩
  · rintro s h ⟨⟨l, rel⟩, hclk⟩
    obtain ⟨s', e, r'⟩ := spec.unblocked rel
    exact ⟨s', e, ⟨l, r'⟩, by rw [ip_unblocked_keeps_now e]; exact hclk⟩
  · rintro s h ⟨⟨l, rel⟩, -⟩
    obtain ⟨w, e, -⟩ := spec.wake rel
    exact ⟨w, e⟩

/-- Instantiate standard `Machines.Calls.Lawful` on the literal native `ipTakes R MB`
at `okT := fun now => now = T` for any capped tick `T.val < U64.max`. -/
theorem IpAdmittedClockSpec.lawfulAt
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev)
    (T : U64) (hCap : T.val < U64.max) :
    Lawful (ipTakes R MB) (ipApi (ipMem R MB)) bound back backUp (IpRelAtCeiling Rel T)
      sized sizedDown (fun now => now = T) (fun _ _ => False) (evidenceOk ev) := by
  have ops := spec.lawfulAtWithoutHeader T hCap
  have hT : callTime T = T.val := callTime_eq_val_of_lt_max hCap
  refine ⟨ops.arrive, ops.pull, ops.call, ?_, ops.want, ops.prepare, ops.unblocked, ops.wake⟩
  rintro s h rq ⟨⟨l, rel⟩, hclk⟩
  obtain ⟨o, prepared, e, relP, stable, k, -, kn⟩ := spec.header rq rel
  have hpEq : prepared = s := ip_header_keeps_ip e
  have hclkP : prepared.host.now.val ≤ callTime T := hpEq ▸ hclk
  refine ⟨o, prepared, e, ⟨⟨l, relP⟩, hclkP⟩, stable, fun hd ho => ?_, fun f ho now _ => ?_⟩
  · obtain ⟨bd, bl, kwrap, ku⟩ := k hd ho
    refine ⟨bd, bl, fun now hnow out hl hsz => ?_, fun f selected => ?_⟩
    · subst now
      obtain ⟨s', out', es, ew, l', d', sd', r', -⟩ := kwrap T hclkP out hl hsz
      exact ⟨s', out', ew, l', d', sd', ⟨_, r'⟩,
        hT.symm ▸ ip_wrap_clock_le ew (hT ▸ hclkP) le_rfl⟩
    · obtain ⟨g, eg, kg⟩ := ku f selected
      refine ⟨g, eg, fun now _ => ?_⟩
      obtain ⟨es, r', -⟩ := kg now
      exact ⟨⟨_, r'⟩, hclkP⟩
  · obtain ⟨es, r', -⟩ := kn f ho now
    exact ⟨⟨_, r'⟩, hclkP⟩

/-- Instantiate standard `Machines.Calls.Answers` on the literal native `ipTakes R MB`
at `okT := fun now => now = T` for any capped tick `T.val < U64.max`. -/
theorem IpAdmittedClockSpec.answersAt
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev headerGuard)
    (T : U64) (hCap : T.val < U64.max) :
    Answers (ipTakes R MB) backUp (IpRelAtCeiling Rel T) (fun now => now = T) (evidenceOk ev) := by
  have hT : callTime T = T.val := callTime_eq_val_of_lt_max hCap
  refine ⟨?_, ?_⟩
  · rintro s h s' now hnow b x why okb ⟨⟨l, rel⟩, hclk⟩ ea hb
    subst now
    obtain ⟨a, s₁, e, -, k⟩ := withArrivalEvidence_apply okb (spec.arriveAt T b rel hclk)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ea.symm.trans e)
    have hclk' : s'.host.now.val ≤ callTime T := hT.symm ▸ ip_arrive_clock_le e (hT ▸ hclk) le_rfl
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er, r'', -⟩ := k x rfl why hb
      exact ⟨s'', er, ⟨_, by simpa [answer] using r''⟩,
        hT.symm ▸ ip_refused_clock_le er (hT ▸ hclk') le_rfl⟩
    · cases c
  · rintro s h s' now hnow x why ⟨⟨l, rel⟩, hclk⟩ ep hb
    subst now
    obtain ⟨p, s₁, es, e, -, -, -, k⟩ := spec.pull T rel
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ep.symm.trans e)
    have hps := IpLayerSend.pull_spec (ipMem R MB) s T
    obtain ⟨himp, _⟩ := Library.ok_pair_inj (hps.symm.trans e)
    cases himp

end SpecProjections

section OkTWeakening

theorem Lawful.weaken_okT {S Bl Ab Rf Ur Rq Rd N K Q A : Type}
    {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {okT okT' : U64 → Prop} {inside : S → U64 → Prop} {arrivalOk : Bl → Prop}
    (himp : ∀ t, okT' t → okT t)
    (hl : Lawful m api bound back backUp Inv sized sizedDown okT inside arrivalOk) :
    Lawful m api bound back backUp Inv sized sizedDown okT' inside arrivalOk where
  arrive := fun now hn b okb inv => hl.arrive now (himp now hn) b okb inv
  pull := fun now hn inv => hl.pull now (himp now hn) inv
  call := fun now hn q adm inv => hl.call now (himp now hn) q adm inv
  header := fun rq inv => by
    obtain ⟨o, p, h1, h2, h3, h4, h5⟩ := hl.header rq inv
    refine ⟨o, p, h1, h2, h3, fun hd ho => ?_, fun f ho now hn => h5 f ho now (himp now hn)⟩
    obtain ⟨hb1, hb2, hw, href⟩ := h4 hd ho
    exact ⟨hb1, hb2, fun now hn out hfit hsz => hw now (himp now hn) out hfit hsz,
      fun f sel => let ⟨g, eg, kg⟩ := href f sel; ⟨g, eg, fun now hn => kg now (himp now hn)⟩⟩
  want := fun now hn rq inv => hl.want now (himp now hn) rq inv
  prepare := fun now hn inv => hl.prepare now (himp now hn) inv
  unblocked := hl.unblocked
  wake := hl.wake

theorem Answers.weaken_okT {S Bl Ab Rf Ur Rq Rd N K Q A : Type}
    {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {okT okT' : U64 → Prop} {arrivalOk : Bl → Prop}
    (himp : ∀ t, okT' t → okT t)
    (ha : Answers m backUp Inv okT arrivalOk) :
    Answers m backUp Inv okT' arrivalOk where
  refused := fun now hn b x why okb inv ea hb => ha.refused now (himp now hn) b x why okb inv ea hb
  pulled := fun now hn x why inv ep hb => ha.pulled now (himp now hn) x why inv ep hb

theorem JoinResolution.weaken_okT {L U Bl Ab Ab' Rf Ur Ur' Rq' Rq Rd N KL KU Q A Q' A' : Type}
    {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL} {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU}
    {I₁ : L → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {I₂ : U → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {okT okT' : U64 → Prop} (himp : ∀ t, okT' t → okT t)
    (res : JoinResolution lo up I₁ I₂ okT) :
    JoinResolution lo up I₁ I₂ okT' where
  takeFailed := res.takeFailed
  failed := fun t h1 h2 hn h3 => res.failed t h1 h2 (himp _ hn) h3
  resolving := res.resolving
  waiting := res.waiting

end OkTWeakening

#print axioms callTime_eq_val_of_lt_max
#print axioms callNow_eq_of_lt_max
#print axioms max_instant_lt_u64_max
#print axioms callTime_eq_val_of_le_max_instant
#print axioms ip_deferred_keeps_now
#print axioms ip_api_call_clock_le
#print axioms IpAdmittedClockSpec.header_decision
#print axioms IpAdmittedClockSpec.wrap_at
#print axioms IpAdmittedClockSpec.of_meetsRfc
#print axioms ipEvolvedRel_admittedClockSpec
#print axioms IpAdmittedClockSpec.lawfulAtWithoutHeader
#print axioms IpAdmittedClockSpec.lawfulAt
#print axioms IpAdmittedClockSpec.answersAt
#print axioms Lawful.weaken_okT
#print axioms Answers.weaken_okT
#print axioms JoinResolution.weaken_okT

end StackGlue.Poll
