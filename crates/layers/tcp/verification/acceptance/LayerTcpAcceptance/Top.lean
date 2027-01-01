import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Seq.ClockAt
import TcpProtoSpec
import RfcFormTcp
import RfcFormTcp.Theorems
import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Scoreboard
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import LayerTcpAcceptance.Calls

/-! # Examples: a host with no rows

The host, the configuration and the arrival that the checks of the cookie admission theorems and of
`TcpLayerTop.tcp_meets_rfc` (`LayerTcpAcceptanceTop`) and of the release theorem
(`LayerTcpAcceptanceRelease`) use. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-- A host with no rows keeps no port. -/
theorem top_slot_none (h : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed))
    (net : fictionet_proto_tcp.segment.Network) (dp : U16) :
    Tcp.persistent_listener_slot topMem h net dp = ok none := by
  unfold Tcp.persistent_listener_slot
  simp only [topMem, emptyRows, bind_ok]
  rw [Tcp.persistent_listener_slot_loop.eq_def]
  simp


/-- The host without rows, with a cookie key. -/
def keyedTop : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) :=
  { topHost with cookies := some { key := Std.Array.repeat 32#usize 0#u8 } }


theorem keyedTop_overflow :
    cookie.Tcp.cookie_overflow topMem keyedTop v4 dummyDecoded ackSegR 0#u64 0#u32 =
      ok (none, keyedTop) :=
  (TcpEffect.Cookie.cookie_overflow_effect topMem keyedTop _ _ _ _ _ _).mpr
    (.unbound rfl (top_slot_none _ _ _))


def topCfgOf : Unit → TcpProtoSpec.HostForm.NamedConfig := fun _ => .all testLocalCfg


def topEndpointCfg : TcpProtoSpec.EndpointConfig where
  rto := { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := some 60000 }
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .count 3
  r2Syn := some (.elapsed 180000)
  keepIdle := 7200000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 1000
  challengeIntervalMs := 1000


/-- An ACK to a closed host, carried by a valid IPv4 packet. -/
def closedAckBytes : List U8 :=
  [0#u8, 1#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0x50#u8, 16#u8, 0#u8, 0#u8, 0xC3#u8, 0x9A#u8, 0#u8, 0#u8]


def ackPacket : List U8 :=
  [0x45#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8,
    0x8E#u8, 0x99#u8, 192#u8, 0#u8, 2#u8, 1#u8, 198#u8, 51#u8, 100#u8, 2#u8] ++ closedAckBytes


def ackDg : fictionet_interface_datagrams.Datagram (Slice U8) :=
  { plainDatagram with packet := sl ackPacket, «end» := 40#u32 }


theorem topHost_prepare_none :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare topMem topHost 0#u64 =
      ok (none, topHost) := by
  refine (TcpEffect.Tcp.prepare_effect topMem topHost 0#u64 _ _).mpr (.quiet ?_)
  simp only [TcpEffect.Tcp.choose_len_eq]
  simp [topHost, testHost, topMem, emptyRows, bind_ok, TcpLayerStepClock.clock_at_eq]


/-- The test host has nothing deferred: `unblocked` leaves it as it is. -/
theorem topHost_unblocked :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked topMem topHost =
      ok topHost := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
  simp [topHost, testHost]


theorem topHost_wake_far :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake topMem topHost =
      ok seq.FAR := by
  simp only [TcpEffect.Tcp.layer_wake_eq]
  simp only [TcpEffect.Tcp.earliest_eq]
  simp (config := {singlePass := true}) only [TcpEffect.Tcp.earliest_loop_eq]
  simp only [topHost, testHost, topMem, emptyRows, bind_ok]
  obtain ⟨h, hh, hhv⟩ := UScalar.div_spec (x := seq.FAR) (y := 2#u64) (by simp)
  have hh_ne0 : h.val ≠ 0 := by
    have hfar : seq.FAR.val = 18446744073709551615 := by
      simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
    simp at hhv; omega
  simp [hh, hh_ne0]


theorem topHost_pull_nothing :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      topMem topHost 0#u64 = ok (.Nothing, topHost) := by
  simp only [TcpEffect.Tcp.takes_pull_eq]
  simp [topHost, testHost]


theorem flatMap_nil_elem {α β : Type} {f : α → List β} {l : List α}
    (h : l.flatMap f = []) : ∀ x ∈ l, f x = [] := by
  intro x hx
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp hx with rfl | hr
    · exact h.1
    · exact ih h.2 hr


theorem flatMap_singleton_exists {α β : Type} {f : α → List β} {l : List α} {b : β}
    (h : l.flatMap f = [b]) :
    ∃ pre e post, l = pre ++ e :: post ∧ f e = [b] ∧
      pre.flatMap f = [] ∧ post.flatMap f = [] := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.flatMap_cons] at h
    cases ha : f a with
    | nil =>
      rw [ha, List.nil_append] at h
      obtain ⟨pre, e, post, rfl, hfe, hpre, hpost⟩ := ih h
      exact ⟨a :: pre, e, post, rfl, hfe, by simp [ha, hpre], hpost⟩
    | cons x xs =>
      rw [ha, List.cons_append] at h
      injection h with hxb htail
      subst hxb
      simp only [List.append_eq_nil_iff] at htail
      obtain ⟨rfl, hrest⟩ := htail
      exact ⟨[], a, rest, rfl, ha, rfl, hrest⟩


theorem subLog_append {Msg : Type} (nm : Nat)
    (l1 l2 : List (TcpProtoSpec.HostForm.HostEv Msg)) :
    TcpProtoSpec.HostForm.subLog nm (l1 ++ l2) =
      TcpProtoSpec.HostForm.subLog nm l1 ++ TcpProtoSpec.HostForm.subLog nm l2 := by
  induction l1 with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | conn n z =>
      simp only [List.cons_append, TcpProtoSpec.HostForm.subLog]
      by_cases h : n = nm <;> simp [h, ih]
    | closed _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | listen _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | ignored _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | discarded _ _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | refused _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | cookie _ _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | cookieHeld _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih
    | dropped _ _ _ => simpa [TcpProtoSpec.HostForm.subLog] using ih


theorem subLog_mem {Msg : Type} (nm : Nat)
    (l : List (TcpProtoSpec.HostForm.HostEv Msg)) (x : TcpProtoSpec.HostForm.Tagged Msg)
    (hx : x ∈ TcpProtoSpec.HostForm.subLog nm l) :
    TcpProtoSpec.HostForm.HostEv.conn nm x ∈ l := by
  induction l with
  | nil => simp [TcpProtoSpec.HostForm.subLog] at hx
  | cons y ys ih =>
    cases y with
    | conn n z =>
      simp only [TcpProtoSpec.HostForm.subLog] at hx
      by_cases h : n = nm
      · subst h
        simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr)
      · simp only [h, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | closed _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | listen _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | ignored _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | discarded _ _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | refused _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | cookie _ _ _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | cookieHeld _ _ => exact List.mem_cons_of_mem _ (ih hx)
    | dropped _ _ _ => exact List.mem_cons_of_mem _ (ih hx)


theorem entries_mem_cases {Msg : Type} (xs : List (TcpProtoSpec.Ev Msg))
    (ent : TcpProtoSpec.Entry Msg) (hxs : ent ∈ TcpProtoSpec.entries xs) :
    (∃ e0 ∈ xs, e0 = .entry ent) ∨ (∃ t s err, ent = .optionReset t s err) ∨
      (∃ e0 ∈ xs, e0 = .rebuilt ent) := by
  induction xs with
  | nil => simp [TcpProtoSpec.entries] at hxs
  | cons z zs ih =>
    have lift : ((∃ e0 ∈ zs, e0 = .entry ent) ∨ (∃ t s err, ent = .optionReset t s err) ∨
        (∃ e0 ∈ zs, e0 = .rebuilt ent)) →
        ((∃ e0 ∈ z :: zs, e0 = .entry ent) ∨ (∃ t s err, ent = .optionReset t s err) ∨
          (∃ e0 ∈ z :: zs, e0 = .rebuilt ent)) := by
      rintro (⟨e0, he0, h⟩ | h | ⟨e0, he0, h⟩)
      · exact Or.inl ⟨e0, List.mem_cons_of_mem _ he0, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨e0, List.mem_cons_of_mem _ he0, h⟩)
    cases z with
    | entry e' =>
      simp only [TcpProtoSpec.entries, List.mem_cons] at hxs
      rcases hxs with rfl | hr
      · exact Or.inl ⟨.entry ent, List.mem_cons_self, rfl⟩
      · exact lift (ih hr)
    | dropped _ _ _ => exact lift (ih hxs)
    | reset t s err =>
      simp only [TcpProtoSpec.entries, List.mem_cons] at hxs
      rcases hxs with rfl | hr
      · exact Or.inr (Or.inl ⟨t, s.bytes, err, rfl⟩)
      · exact lift (ih hr)
    | rebuilt e' =>
      simp only [TcpProtoSpec.entries, List.mem_cons] at hxs
      rcases hxs with rfl | hr
      · exact Or.inr (Or.inr ⟨.rebuilt ent, List.mem_cons_self, rfl⟩)
      · exact lift (ih hr)


theorem eraseFirstAbort_len {nm : Nat} {abs : List (Nat × TcpProtoSpec.HostCalls.QueuedReply)}
    {p : Nat × TcpProtoSpec.HostCalls.QueuedReply}
    (hf : abs.find? (fun x => x.1 == nm) = some p) :
    (TcpProtoSpec.HostCalls.eraseFirstAbort nm abs).length + 1 = abs.length := by
  induction abs with
  | nil => simp at hf
  | cons a rest ih =>
    simp only [List.find?_cons, TcpProtoSpec.HostCalls.eraseFirstAbort] at hf ⊢
    cases h : (a.1 == nm) <;> simp [h] at hf ⊢
    have := ih hf; omega


theorem owedFrom_ge_len {Msg : Type} (st : TcpProtoSpec.HostCalls.OwedState)
    (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (hdown : l.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [])
    (hnodrop : ∀ e ∈ l, ∀ t, e ≠ .droppedReply t)
    (st' : TcpProtoSpec.HostCalls.OwedState)
    (hq : TcpProtoSpec.HostCalls.owedFrom st l = some st') :
    st.replies.length + st.aborts.length ≤ st'.replies.length + st'.aborts.length ∧
      (∀ e ∈ l, match e with
        | .closedOwe _ _ _ _ | .listenOwe _ _ _ _ _ | .cookieOwe _ _ _ _ _
        | .connRstOwe _ _ _ _ _ _ _ | .abortOwe _ _ _ _ _ | .keepAliveAbortOwe _ _ _ _ _ =>
          st.replies.length + st.aborts.length < st'.replies.length + st'.aborts.length
        | _ => True) := by
  induction l generalizing st with
  | nil =>
    simp only [TcpProtoSpec.HostCalls.owedFrom, Option.some.injEq] at hq
    subst hq
    exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at hdown
    obtain ⟨hd_e, hd_rest⟩ := hdown
    simp only [TcpProtoSpec.HostCalls.owedFrom] at hq
    cases hs : TcpProtoSpec.HostCalls.owedStep st e with
    | none => rw [hs] at hq; cases hq
    | some st1 =>
      rw [hs] at hq
      obtain ⟨hle1, hmem1⟩ := ih st1 hd_rest (fun x hx => hnodrop x (List.mem_cons_of_mem _ hx)) hq
      have hq1_ge : st.replies.length + st.aborts.length ≤ st1.replies.length + st1.aborts.length := by
        cases e with
        | host he =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at hs
          split at hs
          · cases hs; exact Nat.le_refl _
          · cases hs
        | closedOwe _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | listenOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | cookieOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | connRstOwe _ _ _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]; simp
        | flushAbort _ nm =>
          simp only [TcpProtoSpec.HostCalls.owedStep] at hs
          cases hf : st.aborts.find? (fun p => p.1 == nm) with
          | none => rw [hf] at hs; cases hs
          | some p =>
            rw [hf] at hs; simp only [Option.some.injEq] at hs; rw [← hs]
            have hlen := eraseFirstAbort_len hf
            simp only [List.length_append, List.length_singleton]; omega
        | sendReply _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | unsentReply _ _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | sendConnReply _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | unsentConnReply _ _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | unsentSeg _ _ _ _ _ _ | pathLimited _ _ _ _ _ _ =>
          simp [TcpProtoSpec.HostCalls.CallsEv.down] at hd_e
        | deferred _ _ | queueReport _ _ _ | release _ _ _ | resolution _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | negativeAdvice _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | pullReport _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | unmatchedIcmp _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | unmatchedPath _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | hostRefused _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | localSetting _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | clockTick _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | upperRefusal _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs]
        | droppedReply t => exact absurd rfl (hnodrop _ List.mem_cons_self t)
      refine ⟨Nat.le_trans hq1_ge hle1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · cases x with
        | closedOwe _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | listenOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | connRstOwe _ _ _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | cookieOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
          simp only [TcpProtoSpec.HostCalls.owedStep, Option.some.injEq] at hs
          rw [← hs] at hle1; simp at hle1; omega
        | _ => trivial
      · have hm := hmem1 x hrest
        cases x with
        | closedOwe _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | listenOwe _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | connRstOwe _ _ _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | cookieOwe _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ => exact Nat.lt_of_le_of_lt hq1_ge hm
        | _ => trivial


theorem no_sent_recv_phase_start (a : TcpProtoSpec.Agreed) (tr : List TcpProtoSpec.Event)
    (hno : ∀ e ∈ tr, (∀ tx, e ≠ .sent tx) ∧ (∀ rx, e ≠ .received rx)) :
    TcpProtoSpec.phase a tr = .start := by
  have hrxs : TcpProtoSpec.rxs tr = [] := by
    unfold TcpProtoSpec.rxs
    rw [List.filterMap_eq_nil_iff]
    intro e he
    cases e with
    | received x => exact absurd rfl ((hno _ he).2 x)
    | _ => rfl
  have htxs : TcpProtoSpec.txs tr = [] := by
    unfold TcpProtoSpec.txs
    rw [List.filterMap_eq_nil_iff]
    intro e he
    cases e with
    | sent x => exact absurd rfl ((hno _ he).1 x)
    | _ => rfl
  unfold TcpProtoSpec.phase TcpProtoSpec.established TcpProtoSpec.peerSyn TcpProtoSpec.ourSyns
  rw [hrxs, htxs]
  rfl


theorem prefix_record_empty {Msg Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig}
    {staleOffer : TcpProtoSpec.HostForm.Inc Msg → Nat → List (Option Bool)}
    {handedOff : TcpProtoSpec.HostForm.Inc Msg → Bool}
    (pre suf : List (TcpProtoSpec.HostForm.HostEv Msg))
    (cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)) (nm : Nat)
    (hrr : TcpProtoSpec.HostForm.RecReads cfgOf secret tolPpm cfg
      (TcpProtoSpec.HostForm.subLog nm (pre ++ suf)) (cs nm) staleOffer handedOff)
    (hab_pre : pre.flatMap TcpProtoSpec.HostForm.HostEv.above = [])
    (hbel_pre : pre.flatMap TcpProtoSpec.HostForm.HostEv.below = [])
    (hdown_pre : ∀ d ∈ pre.flatMap TcpProtoSpec.HostForm.HostEv.down,
      ∀ src dst b ec df m, d ≠ .conn src dst (.segment b ec df m))
    (hno_rb : ∀ x ∈ TcpProtoSpec.HostForm.subLog nm pre, ∀ en, x.ev ≠ .rebuilt en) :
    TcpProtoSpec.HostForm.recordAt cs pre nm = ⟨[], []⟩ := by
  have hsub_app := subLog_append nm pre suf
  have hawaits : TcpProtoSpec.HostForm.awaitsAt nm pre = none := by
    unfold TcpProtoSpec.HostForm.awaitsAt
    rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
    intro x hx
    have ha := flatMap_nil_elem hab_pre _ (subLog_mem nm pre x hx)
    simp only [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
      List.map_eq_nil_iff] at ha
    cases hxev : x.ev with
    | entry ent =>
      cases ent with
      | user _ uc => cases uc <;> simp [hxev, TcpProtoSpec.Ev.above] at ha ⊢
      | _ => simp [TcpProtoSpec.Ev.isOpen]
    | _ => simp [TcpProtoSpec.Ev.isOpen]
  have hno_sr_pre : ∀ x ∈ TcpProtoSpec.HostForm.subLog nm pre,
      (∀ tx sm, x.ev ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, x.ev ≠ .entry (.received rx rm)) ∧
      (∀ t uc, x.ev = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) ∧ (∀ en, x.ev ≠ .rebuilt en) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk_all : (TcpProtoSpec.HostForm.subLog nm (pre ++ suf))[k]? =
        some (TcpProtoSpec.HostForm.subLog nm pre)[k] := by
      rw [hsub_app, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    obtain ⟨c, -, htag⟩ := hrr.2.2.2.2.2.2.2.1 k _ hk_all
    have hmem := subLog_mem nm pre _ (List.getElem_mem hk)
    refine ⟨?_, ?_, ?_, fun en => hno_rb _ hx en⟩
    · intro tx sm heq
      have hpair := htag.2.1 (by simp [heq, TcpProtoSpec.Ev.addressed])
      have hd : TcpProtoSpec.HostForm.Down.conn c.pair.localSocket.address c.pair.remoteSocket.address
          (.segment tx.bytes tx.ect tx.dontFragment sm) ∈ pre.flatMap TcpProtoSpec.HostForm.HostEv.down :=
        List.mem_flatMap.mpr ⟨_, hmem, by
          simp [TcpProtoSpec.HostForm.HostEv.down, TcpProtoSpec.HostForm.Tagged.down,
            hpair, heq, TcpProtoSpec.Ev.down]⟩
      exact hdown_pre _ hd _ _ _ _ _ _ rfl
    · intro rx rm heq
      have hpair := htag.2.1 (by simp [heq, TcpProtoSpec.Ev.addressed])
      have hb := flatMap_nil_elem hbel_pre _ hmem
      simp [TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostForm.Tagged.below,
        hpair, heq, TcpProtoSpec.Ev.below] at hb
    · intro t uc heq
      have ha := flatMap_nil_elem hab_pre _ hmem
      cases uc <;> simp [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
        heq, TcpProtoSpec.Ev.above] at ha ⊢
  obtain ⟨⟨c0, rest, hcs, hfresh, hcar⟩, hlink, -, -, -, hlog, -, -, hoks⟩ := hrr
  have hpre_take : (((cs nm).map fun x => x.own).flatten).take (TcpProtoSpec.HostForm.subLog nm pre).length =
      (TcpProtoSpec.HostForm.subLog nm pre).map TcpProtoSpec.HostForm.Tagged.ev := by
    rw [← hlog, hsub_app, List.map_append, List.take_left' (by simp)]
  have hno_ev_take : ∀ e ∈ (((cs nm).map fun x => x.own).flatten).take (TcpProtoSpec.HostForm.subLog nm pre).length,
      (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
      (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) ∧ (∀ en, e ≠ .rebuilt en) := by
    rw [hpre_take]
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hno_sr_pre x hx
  have hcur_no_sr : ∀ (incs : List (TcpProtoSpec.HostForm.Inc Msg))
      (before : Option (TcpProtoSpec.Conn Msg)) (k : Nat) c l,
      (∀ d0 r0, incs = d0 :: r0 → d0.start = .fresh ∧ d0.carried = []) →
      TcpProtoSpec.Linked before (incs.map TcpProtoSpec.HostForm.Inc.toConn) →
      (∀ d ∈ incs, d.Ok cfgOf secret tolPpm cfg (staleOffer d) (handedOff d)) →
      (∀ e ∈ ((incs.map fun x => x.own).flatten).take k,
        (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
        (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) ∧ (∀ en, e ≠ .rebuilt en)) →
      TcpProtoSpec.HostForm.current incs k = some (c, l) →
      c ∈ incs ∧ (∃ m, l = c.carried ++ c.own.take m ∧ c.carried = []) ∧
        ∀ e ∈ l, (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
          (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) ∧ (∀ en, e ≠ .rebuilt en) := by
    intro incs
    induction incs with
    | nil => intro _ _ _ _ _ _ _ _ hc; simp [TcpProtoSpec.HostForm.current] at hc
    | cons d rest ih =>
      intro before k c l hfirst hlnk hok hev hcur'
      obtain ⟨hstart_d, hcar_d⟩ := hfirst d rest rfl
      cases rest with
      | nil =>
        simp only [TcpProtoSpec.HostForm.current, Option.some.injEq, Prod.mk.injEq] at hcur'
        obtain ⟨rfl, rfl⟩ := hcur'
        refine ⟨List.mem_cons_self, ⟨k, rfl, hcar_d⟩, fun e he => ?_⟩
        simp only [hcar_d, List.nil_append] at he
        exact hev e (by simpa using he)
      | cons d2 rest2 =>
        simp only [TcpProtoSpec.HostForm.current] at hcur'
        split at hcur'
        · rename_i hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at hcur'
          obtain ⟨rfl, rfl⟩ := hcur'
          refine ⟨List.mem_cons_self, ⟨k, rfl, hcar_d⟩, fun e he => ?_⟩
          simp only [hcar_d, List.nil_append] at he
          have hsub : d.own.take k = (((d :: d2 :: rest2).map fun x => x.own).flatten).take k := by
            simp only [List.map_cons, List.flatten_cons, List.take_append_of_le_length (Nat.le_of_lt hlt)]
          rw [hsub] at he
          exact hev e he
        · rename_i hge
          have hle : d.own.length ≤ k := Nat.le_of_not_lt hge
          have hd_no_sr : ∀ e ∈ d.own, (∀ tx sm, e ≠ .entry (.sent tx sm)) ∧ (∀ rx rm, e ≠ .entry (.received rx rm)) ∧
              (∀ t uc, e = .entry (.user t uc) → match uc with | .openActive .. => False | _ => True) ∧ (∀ en, e ≠ .rebuilt en) := by
            intro e he
            apply hev e
            simp only [List.map_cons, List.flatten_cons]
            rw [List.take_append]
            exact List.mem_append_left _ (by rwa [List.take_of_length_le hle])
          have hd_shape : TcpProtoSpec.ShapeOk (TcpProtoSpec.entries d.own) := by
            obtain ⟨_, -, -, htr⟩ := hok d List.mem_cons_self
            have hlog_d : d.log = d.own := by simp [TcpProtoSpec.Conn.log, hcar_d]
            rw [hlog_d] at htr
            exact htr.1
          have hd2_fresh : d2.start = .fresh ∧ d2.carried = [] := by
            obtain ⟨-, hns, hcar2⟩ := hlnk.1
            have hns_f : TcpProtoSpec.nextStart d.toConn before = .fresh := by
              unfold TcpProtoSpec.nextStart TcpProtoSpec.Conn.proto TcpProtoSpec.Conn.log
              rw [hcar_d, List.nil_append]
              cases hgl : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).getLast? with
              | none => rfl
              | some ev_last =>
                cases ev_last with
                | received rx =>
                  exfalso
                  have hmem_p : TcpProtoSpec.Event.received rx ∈ TcpProtoSpec.proj (TcpProtoSpec.entries d.own) :=
                    List.mem_of_getLast? hgl
                  unfold TcpProtoSpec.proj at hmem_p
                  obtain ⟨ent, hent, hte⟩ := List.mem_filterMap.mp hmem_p
                  rcases entries_mem_cases d.own ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩ | ⟨e0, he0, rfl⟩
                  · cases ent with
                    | received rx' rm' => exact (hd_no_sr _ he0).2.1 rx' rm' rfl
                    | wire we =>
                      simp only [TcpProtoSpec.Entry.event?, Option.some.injEq] at hte
                      subst hte
                      exact hd_shape _ hent
                    | user _ uc => cases uc <;> simp [TcpProtoSpec.Entry.event?] at hte
                    | _ => simp [TcpProtoSpec.Entry.event?] at hte
                  · simp [TcpProtoSpec.Entry.event?] at hte
                  · exact absurd rfl ((hd_no_sr _ he0).2.2.2 ent)
                | closed tc cause =>
                  have hd_proj_no_sr : ∀ e ∈ TcpProtoSpec.proj (TcpProtoSpec.entries d.own),
                      (∀ tx, e ≠ .sent tx) ∧ (∀ rx, e ≠ .received rx) := by
                    intro e he
                    unfold TcpProtoSpec.proj at he
                    obtain ⟨ent, hent, hte⟩ := List.mem_filterMap.mp he
                    rcases entries_mem_cases d.own ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩ | ⟨e0, he0, rfl⟩
                    · cases ent with
                      | sent tx' sm' => exact absurd rfl ((hd_no_sr _ he0).1 tx' sm')
                      | received rx' rm' => exact absurd rfl ((hd_no_sr _ he0).2.1 rx' rm')
                      | wire we =>
                        simp only [TcpProtoSpec.Entry.event?, Option.some.injEq] at hte
                        subst hte
                        exact ⟨fun _ h => by subst h; exact hd_shape _ hent,
                          fun _ h => by subst h; exact hd_shape _ hent⟩
                      | user _ uc =>
                        cases uc <;> simp [TcpProtoSpec.Entry.event?] at hte
                        subst hte
                        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | _ => simp [TcpProtoSpec.Entry.event?] at hte
                    · simp [TcpProtoSpec.Entry.event?] at hte
                    · exact absurd rfl ((hd_no_sr _ he0).2.2.2 ent)
                  have hclose_not_sr : TcpProtoSpec.CloseOk d.agreed
                      ((TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast) tc cause := by
                    obtain ⟨_, -, -, htr⟩ := hok d List.mem_cons_self
                    have hlog_d : d.log = d.own := by simp [TcpProtoSpec.Conn.log, hcar_d]
                    rw [hlog_d] at htr
                    have hv_d := htr.2.2.2.2.1
                    have hne : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)) ≠ [] := by
                      intro h0; rw [h0] at hgl; cases hgl
                    obtain ⟨init, last, hsp⟩ := (List.eq_nil_or_concat _).resolve_left hne
                    rw [List.concat_eq_append] at hsp
                    have hlast_eq : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).getLast? = some last := by
                      rw [hsp]; simp
                    rw [hgl] at hlast_eq; cases hlast_eq
                    have hinit_eq : (TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast = init := by
                      rw [hsp]; simp
                    rw [hinit_eq]
                    have hwp_last : ∀ (acc xs : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event),
                        (acc ++ xs, e) ∈ TcpProtoSpec.withPrefixAux acc (xs ++ [e]) := by
                      intro acc xs e
                      induction xs generalizing acc with
                      | nil => simp [TcpProtoSpec.withPrefixAux]
                      | cons y ys ih =>
                        simp only [List.cons_append, TcpProtoSpec.withPrefixAux, List.mem_cons]
                        right; simpa [List.append_assoc] using ih (acc ++ [y])
                    have hev_c := hv_d.2.2.2.2.2.2.2.2.2.2 (init, .closed tc cause)
                      (by rw [hsp]; exact hwp_last [] init (.closed tc cause))
                    exact hev_c.2.2.2.2.2.2
                  have hph_start : TcpProtoSpec.phase d.agreed
                      ((TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast) = .start :=
                    no_sent_recv_phase_start d.agreed _ (fun e he =>
                      hd_proj_no_sr e (List.dropLast_subset _ he))
                  cases cause with
                  | toListenTimeout =>
                    exfalso
                    have hrel : TcpProtoSpec.relistens d.agreed
                        ((TcpProtoSpec.proj (TcpProtoSpec.entries d.own)).dropLast) = true := hclose_not_sr
                    simp [TcpProtoSpec.relistens, hph_start] at hrel
                  | hardIcmp passive =>
                    exfalso
                    rcases hclose_not_sr with hph | hph <;> (rw [hph_start] at hph; cases hph)
                  | _ => rfl
                | _ => rfl
            rw [hns_f] at hns
            have hns' : d2.start = .fresh := hns.resolve_right (fun ⟨h, _⟩ => by cases h)
            rw [hns'] at hcar2
            exact ⟨hns', hcar2⟩
          obtain ⟨hmem_r, hcar_r, hno_r⟩ := ih (some d.toConn) (k - d.own.length) c l
            (fun _ _ h => by injection h with h1 _; subst h1; exact hd2_fresh)
            hlnk.2
            (fun x hx => hok x (List.mem_cons_of_mem _ hx))
            (fun e he => by
              apply hev e
              simp only [List.map_cons, List.flatten_cons]
              rw [List.take_append]
              exact List.mem_append_right _ he)
            hcur'
          exact ⟨List.mem_cons_of_mem _ hmem_r, hcar_r, hno_r⟩
  unfold TcpProtoSpec.HostForm.recordAt
  rw [hawaits]
  unfold TcpProtoSpec.HostForm.stateOf
  cases hcur : TcpProtoSpec.HostForm.current (cs nm) (TcpProtoSpec.HostForm.subLog nm pre).length with
  | none => rfl
  | some cl =>
    obtain ⟨c, l⟩ := cl
    by_cases hend : TcpProtoSpec.ended (TcpProtoSpec.proj (TcpProtoSpec.entries l)) = true
    · simp [hend]
    · simp only [hend, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hc_mem, ⟨m, hl_eq, hc_car⟩, hl_no_sr⟩ := hcur_no_sr (cs nm) none
        (TcpProtoSpec.HostForm.subLog nm pre).length c l
        (fun _ _ h => by rw [hcs] at h; injection h with h1 _; subst h1; exact ⟨hfresh, hcar⟩)
        hlink hoks hno_ev_take hcur
      have hc_shape : TcpProtoSpec.ShapeOk (TcpProtoSpec.entries c.own) := by
        obtain ⟨_, -, -, htr⟩ := hoks c hc_mem
        have hlog_c : c.log = c.own := by simp [TcpProtoSpec.Conn.log, hc_car]
        rw [hlog_c] at htr
        exact htr.1
      have hproj_no_sr : ∀ e ∈ TcpProtoSpec.proj (TcpProtoSpec.entries l),
          (∀ tx, e ≠ .sent tx) ∧ (∀ rx, e ≠ .received rx) := by
        intro e he
        unfold TcpProtoSpec.proj at he
        obtain ⟨ent, hent, hte⟩ := List.mem_filterMap.mp he
        rcases entries_mem_cases l ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩ | ⟨e0, he0, rfl⟩
        · cases ent with
          | sent tx sm => exact absurd rfl ((hl_no_sr _ he0).1 tx sm)
          | received rx rm => exact absurd rfl ((hl_no_sr _ he0).2.1 rx rm)
          | wire we =>
            simp only [TcpProtoSpec.Entry.event?, Option.some.injEq] at hte
            subst hte
            have hent_c : TcpProtoSpec.Entry.wire we ∈ TcpProtoSpec.entries c.own := by
              rw [hl_eq, hc_car, List.nil_append] at he0
              have he0_c : TcpProtoSpec.Ev.entry (TcpProtoSpec.Entry.wire we) ∈ c.own :=
                List.mem_of_mem_take he0
              clear hent hc_shape
              generalize c.own = xs at he0_c ⊢
              induction xs with
              | nil => cases he0_c
              | cons z zs ihz =>
                rcases List.mem_cons.mp he0_c with rfl | hr
                · exact List.mem_cons_self
                · cases z with
                  | entry _ => exact List.mem_cons_of_mem _ (ihz hr)
                  | dropped _ _ _ => exact ihz hr
                  | reset _ _ _ => exact List.mem_cons_of_mem _ (ihz hr)
                  | rebuilt _ => exact List.mem_cons_of_mem _ (ihz hr)
            have hsh := hc_shape _ hent_c
            constructor
            · intro tx h; subst h; exact hsh
            · intro rx h; subst h; exact hsh
          | user _ uc =>
            cases uc <;> simp [TcpProtoSpec.Entry.event?] at hte
            subst hte
            exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          | _ => simp [TcpProtoSpec.Entry.event?] at hte
        · simp [TcpProtoSpec.Entry.event?] at hte
        · exact absurd rfl ((hl_no_sr _ he0).2.2.2 ent)
      rw [no_sent_recv_phase_start c.agreed _ hproj_no_sr]
      have hno_active : TcpProtoSpec.HostForm.activeOpen l = false := by
        unfold TcpProtoSpec.HostForm.activeOpen TcpProtoSpec.lastCall
        rw [beq_eq_false_iff_ne]
        intro heq
        have hmem := List.mem_of_head? heq
        obtain ⟨ent, hent_rev, hf⟩ := List.mem_filterMap.mp hmem
        have hent := List.mem_reverse.mp hent_rev
        rcases entries_mem_cases l ent hent with ⟨e0, he0, rfl⟩ | ⟨t, s, err, rfl⟩ | ⟨e0, he0, rfl⟩
        · cases ent with
          | user t uc =>
            have hna := (hl_no_sr _ he0).2.2.1 t uc rfl
            cases uc <;> simp at hf hna
          | _ => simp at hf
        · simp at hf
        · exact absurd rfl ((hl_no_sr _ he0).2.2.2 ent)
      simp [hno_active]


theorem toHostLog_above_nil {Msg : Type} (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (h : l.flatMap TcpProtoSpec.HostCalls.CallsEv.above = []) :
    (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.above = [] := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    cases z with
    | host he =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, List.append_eq_nil_iff]
      exact ⟨h.1, ih h.2⟩
    | abortOwe _ _ _ _ _ | release _ _ _ =>
      simp [TcpProtoSpec.HostCalls.CallsEv.above] at h
    | keepAliveAbortOwe _ _ _ _ _ =>
      simpa [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.above,
        TcpProtoSpec.HostForm.Tagged.above, TcpProtoSpec.Ev.above] using ih h.2
    | pathLimited _ _ _ _ _ _ lost | unsentSeg _ _ _ _ _ lost =>
      cases lost <;> simpa [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.above,
        TcpProtoSpec.HostForm.Tagged.above, TcpProtoSpec.Ev.above] using ih h.2
    | _ =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.above,
        TcpProtoSpec.HostForm.Tagged.above, TcpProtoSpec.Ev.above,
        List.flatMap_cons, List.nil_append]
      exact ih h.2


theorem toHostLog_below_nil {Msg : Type} (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (h : l.flatMap TcpProtoSpec.HostCalls.CallsEv.below = []) :
    (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.below = [] := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    cases z with
    | host he =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, List.append_eq_nil_iff]
      have h1 : he.below = [] := by
        simpa [TcpProtoSpec.HostCalls.CallsEv.below] using h.1
      exact ⟨h1, ih h.2⟩
    | closedOwe _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | listenOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | cookieOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | connRstOwe _ _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
      simp only [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below,
        List.flatMap_cons, List.flatMap_nil, List.nil_append]
      exact ih h.2
    | release t n startsClose =>
      cases startsClose <;> simpa [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.below,
        TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] using ih h.2
    | pathLimited =>
      simp [TcpProtoSpec.HostCalls.CallsEv.below] at h
    | unsentSeg _ _ _ _ _ lost => cases lost <;> exact ih h.2
    | _ =>
      simp only [TcpProtoSpec.HostCalls.toHostLog]
      exact ih h.2


theorem toHostLog_down_nil {Msg : Type} (l : List (TcpProtoSpec.HostCalls.CallsEv Msg))
    (h : l.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [])
    (hno : ∀ z ∈ l, (∀ t a r bs, z ≠ .closedOwe t a r bs) ∧ (∀ t nm a r bs, z ≠ .listenOwe t nm a r bs) ∧
      (∀ t nm p x m tx mr, z ≠ .connRstOwe t nm p x m tx mr) ∧
      (∀ t nm p tx mr, z ≠ .abortOwe t nm p tx mr) ∧
      (∀ t nm p tx mr, z ≠ .keepAliveAbortOwe t nm p tx mr) ∧
      (∀ t a diffserv r bs, z ≠ .cookieOwe t a diffserv r bs)) :
    ∀ d ∈ (TcpProtoSpec.HostCalls.toHostLog l).flatMap TcpProtoSpec.HostForm.HostEv.down,
      ∀ src dst b ec df m, d ≠ .conn src dst (.segment b ec df m) := by
  induction l with
  | nil => intro d hd; simp [TcpProtoSpec.HostCalls.toHostLog] at hd
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
    have hz := hno z List.mem_cons_self
    have hzs := fun w hw => hno w (List.mem_cons_of_mem _ hw)
    cases z with
    | closedOwe t a r bs => exact absurd rfl (hz.1 t a r bs)
    | listenOwe t nm a r bs => exact absurd rfl (hz.2.1 t nm a r bs)
    | connRstOwe t nm p x m tx mr => exact absurd rfl (hz.2.2.1 t nm p x m tx mr)
    | abortOwe t nm p tx mr => exact absurd rfl (hz.2.2.2.1 t nm p tx mr)
    | keepAliveAbortOwe t nm p tx mr => exact absurd rfl (hz.2.2.2.2.1 t nm p tx mr)
    | cookieOwe t a diffserv r bs => exact absurd rfl (hz.2.2.2.2.2 t a diffserv r bs)
    | host he =>
      intro d hd
      have hhe : he.down = [] := h.1
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, hhe, List.nil_append] at hd
      exact ih h.2 hzs d hd
    | unsentSeg _ _ _ _ _ _ =>
      simp [TcpProtoSpec.HostCalls.CallsEv.down] at h
    | pathLimited =>
      simp [TcpProtoSpec.HostCalls.CallsEv.down] at h
    | negativeAdvice nm pair t =>
      intro d hd src dst b ec df m hseg
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, TcpProtoSpec.HostForm.HostEv.down,
        TcpProtoSpec.HostForm.Tagged.down, TcpProtoSpec.Ev.down, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.mem_cons] at hd
      rcases hd with rfl | hd
      · cases hseg
      · exact ih h.2 hzs d hd src dst b ec df m hseg
    | release t n startsClose =>
      intro d hd
      cases startsClose <;>
        simp only [TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.HostEv.down,
          Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.flatMap_cons,
          List.nil_append] at hd <;>
        exact ih h.2 hzs d hd
    | _ =>
      intro d hd
      simp only [TcpProtoSpec.HostCalls.toHostLog, List.flatMap_cons, TcpProtoSpec.HostForm.HostEv.down,
        TcpProtoSpec.HostForm.Tagged.down, List.nil_append] at hd
      exact ih h.2 hzs d hd


theorem ackPacket_sl_val : ackDg.packet.val = ackPacket :=
  Slice.from_val _ _


theorem stateOf_none_listening {Msg : Type} (cs : List (TcpProtoSpec.HostForm.Inc Msg))
    (k : Nat) : (TcpProtoSpec.HostForm.stateOf cs k none).listening = [] := by
  unfold TcpProtoSpec.HostForm.stateOf
  cases TcpProtoSpec.HostForm.current cs k with
  | none => rfl
  | some cl =>
    dsimp only
    split
    · rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl

end TcpLayerAcceptance
