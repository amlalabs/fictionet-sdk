import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A retransmission timeout ends every open recovery round. -/
theorem specRound_of_rto {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {t : Nat} {es : List (Entry Msg)}
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, Quiet e) : SpecRound row inc' := by
  intro _ _ episode _
  have noEpisode := lossEpisode_fst_snoc_timer inc.agreed (entries inc.log) t
  have tail := append_quiet_of_snoc (lossEpisode inc.agreed)
    (lossEpisode_snoc_quiet inc.agreed) (entries inc.log ++ [.timerExpired t]) es quiet
  have history : entries inc'.log = (entries inc.log ++ [.timerExpired t]) ++ es := by
    rw [log]
    simp
  rw [agreed, history, tail, noEpisode] at episode
  cases episode

/-! ## A received segment -/

theorem proj_snoc_received (tr : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

/-- An entry an arrival's reaction appends after the received segment: a
quiet entry or the loss detection of a fast retransmit or SACK entry. -/
def Reaction (e : Entry Msg) : Prop := Quiet e ∨ ∃ t y, e = .lossDetected t y

/-- A reaction entry keeps the sending state: it is no protocol event, or a
`cwndReduced`. -/
theorem sndState_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : sndState a (proj (tr ++ [e])) = sndState a (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact sndState_snoc_quiet a tr e q
  · rw [proj_snoc_none tr _ rfl]

/-- NewReno's recovery end over a run of reaction entries: unchanged, or a
loss detection in the run opened an episode and moved it to SND.NXT. -/
theorem newRenoRecoveryEnd_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) :
    newRenoRecoveryEnd a (tr ++ es) = newRenoRecoveryEnd a tr ∨
      ((∃ t y, Entry.lossDetected t y ∈ es) ∧
        newRenoRecoveryEnd a (tr ++ es) = some (sndState a (proj tr)).nxt) := by
  induction es generalizing tr with
  | nil => exact Or.inl (by simp)
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    have hs := sndState_snoc_reaction a tr e qe
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    have hstep : newRenoRecoveryEnd a (tr ++ [e]) = newRenoRecoveryEnd a tr ∨
        ((∃ t y, e = Entry.lossDetected t y) ∧
          newRenoRecoveryEnd a (tr ++ [e]) = some (sndState a (proj tr)).nxt) := by
      rcases qe with qq | ⟨t, y, rfl⟩
      · exact Or.inl (newRenoRecoveryEnd_snoc_quiet a tr e qq)
      · have hv : newRenoRecoveryEnd a (tr ++ [.lossDetected t y]) =
            if (lossEpisode a tr).1.isNone then some (sndState a (proj tr)).nxt
            else newRenoRecoveryEnd a tr := by
          unfold newRenoRecoveryEnd
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        by_cases he : (lossEpisode a tr).1.isNone = true
        · exact Or.inr ⟨⟨t, y, rfl⟩, by rw [hv, ite_eq_left_of_eq_true _ _ (eq_true he)]⟩
        · exact Or.inl (by rw [hv, ite_eq_right_of_eq_false _ _ (eq_false he)])
    rcases ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) with h1 | ⟨⟨t, y, hm⟩, h1⟩
    · rw [h1]
      rcases hstep with h2 | ⟨⟨t, y, rfl⟩, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨⟨t, y, List.mem_cons_self⟩, h2⟩
    · rw [hs] at h1
      exact Or.inr ⟨⟨t, y, List.mem_cons_of_mem e hm⟩, h1⟩

theorem append_reaction_of_snoc {β : Type} (f : List (Entry Msg) → β)
    (hsnoc : ∀ tr e, Reaction e → f (tr ++ [e]) = f tr) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) : f (tr ++ es) = f tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)),
      hsnoc tr e (q e List.mem_cons_self)]

theorem limitedSent_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : limitedSent a (tr ++ [e]) = limitedSent a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact limitedSent_snoc_quiet a tr e q
  · unfold limitedSent
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dupAcks_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : dupAcks a (tr ++ [e]) = dupAcks a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact dupAcks_snoc_quiet a tr e q
  · unfold dupAcks
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A reaction entry never ends a loss episode: a quiet entry keeps it, a
loss detection opens one or keeps the open one. -/
theorem lossEpisode_none_of_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) (h : (lossEpisode a (tr ++ [e])).1 = none) : (lossEpisode a tr).1 = none := by
  rcases r with q | ⟨t, y, rfl⟩
  · rwa [lossEpisode_snoc_quiet a tr e q] at h
  · unfold lossEpisode at h ⊢
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    dsimp only at h
    split at h
    · rename_i ep hep
      rw [hep] at h
      cases h
    · cases h

theorem lossEpisode_none_of_append_reaction (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Reaction e) (h : (lossEpisode a (tr ++ es)).1 = none) :
    (lossEpisode a tr).1 = none := by
  induction es generalizing tr with
  | nil => simpa using h
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp] at h
    exact lossEpisode_none_of_snoc_reaction a tr e (q e List.mem_cons_self)
      (ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)) h)

/-- An old acknowledgment neither opens nor ends a loss episode. -/
theorem lossEpisode_fst_snoc_received_old (a : Agreed) (tr : List (Entry Msg)) (x : Rx)
    (m : RecvMore) (old : acksNew a (proj tr) x = false) :
    (lossEpisode a (tr ++ [.received x m])).1 = (lossEpisode a tr).1 := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  split
  · rename_i ep hep
    rw [old, Bool.and_false]
    simp
  · rename_i hep
    split <;> (try split) <;> simp_all

theorem una_of_earliest {a : Agreed} {p : List Event} {y : UInt32}
    (h : earliestOutstanding a p = some y) : (sndState a p).una = y := by
  unfold earliestOutstanding at h
  dsimp only at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem earliestRtoPosition_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : earliestRtoPosition a (tr ++ [e]) = earliestRtoPosition a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact earliestRtoPosition_snoc_quiet a tr e q
  · have hp : proj (tr ++ [.lossDetected t y]) = proj tr := proj_snoc_none tr _ rfl
    have hd : deferredRtoOrigin a (tr ++ [.lossDetected t y]) = deferredRtoOrigin a tr := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [earliestRtoPosition, hp, hd]

theorem ordinaryRtoStallSince_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y := by
  rcases r with q | ⟨t, z, rfl⟩
  · exact ordinaryRtoStallSince_snoc_quiet a tr e q y hpos
  · have hp : proj (tr ++ [.lossDetected t z]) = proj tr := proj_snoc_none tr _ rfl
    have hd : deferredRtoOrigin a (tr ++ [.lossDetected t z]) = deferredRtoOrigin a tr := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases rto_position_cases a tr y hpos with hout | ⟨o, ho, hseq⟩
    · unfold ordinaryRtoStallSince
      rw [hd]
      unfold stalledSince
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hp, hout, ite_true]
    · exact ordinary_of_origin a tr _ y o ho hseq hd

theorem retransmissionTimeouts_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) (y : UInt32) (hpos : earliestRtoPosition a tr = some y) :
    retransmissionTimeouts a (tr ++ [e]) y = retransmissionTimeouts a tr y := by
  have ht : ∀ t, e ≠ .timerExpired t := by
    rcases r with q | ⟨t, z, rfl⟩
    · exact q.2.1
    · intro t' h; cases h
  have hr : ∀ x m, e ≠ .received x m := by
    rcases r with q | ⟨t, z, rfl⟩
    · exact not_received q
    · intro x m h; cases h
  rw [retransmissionTimeouts_snoc_other a tr y e ht hr, earliestRtoPosition_snoc_reaction a tr e r, hpos]
  simp

/-! ## A sent segment -/

theorem ordinary_eq (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) :
    ordinaryRtoStallSince a tr y =
      (((deferredRtoOrigin a tr).filter (fun origin => origin.seq == y)).map (·.time)).or
        (stalledSince a tr y) := rfl

theorem or_keep {D A A' : Option Nat} {s : Nat} (h : D.or A = some s)
    (k : A = some s → A' = some s) : D.or A' = some s := by
  cases D <;> simp_all

/-- A send never ends a running physical stall. -/
theorem stalledSince_sent_keep (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore)
    (y : UInt32) {s : Nat} (h : stalledSince a tr y = some s) :
    stalledSince a (tr ++ [.sent x m]) y = some s := by
  unfold stalledSince at h ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, h]
  dsimp only
  split <;> rfl

theorem proj_snoc_sent (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    proj (tr ++ [.sent x m]) = proj tr ++ [.sent x] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

theorem newRenoRecoveryEnd_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx)
    (m : SendMore) :
    newRenoRecoveryEnd a (tr ++ [.sent x m]) =
      if (sndState a (proj tr)).iss.isNone && x.seg.isSyn then some (x.seg.header.seq + 1)
      else newRenoRecoveryEnd a tr := by
  unfold newRenoRecoveryEnd
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem timeouts_before_snoc (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (notTimer : ∀ t, e ≠ .timerExpired t)
    (count : 0 < retransmissionTimeouts a (tr ++ [e]) y) :
    0 < retransmissionTimeouts a tr y := by
  cases e with
  | timerExpired t => exact (notTimer t rfl).elim
  | received x m =>
    rw [retransmissionTimeouts_snoc_received] at count
    split at count
    · omega
    · split at count <;> omega
  | _ =>
    all_goals
      rw [retransmissionTimeouts_snoc_other] at count
      · split at count <;> omega
      · exact notTimer
      · intro _ _ impossible; cases impossible

theorem timeouts_before_received_trigger (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    {j : Nat} {x : Rx} {m : RecvMore}
    (trigger : lastTrigger tr = some (j, .received x m))
    (count : 0 < retransmissionTimeouts a tr y) :
    0 < retransmissionTimeouts a (tr.take j) y := by
  induction tr using List.reverseRecOn with
  | nil => exact (Nat.lt_irrefl 0 count).elim
  | append_singleton pre last ih =>
    cases reaction : last.isReaction with
    | true =>
      have before : lastTrigger pre = some (j, .received x m) := by
        rwa [lastTrigger_snoc_reaction _ _ reaction] at trigger
      have inside := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? before)).1
      rw [List.take_append_of_le_length (Nat.le_of_lt inside)]
      apply ih before (timeouts_before_snoc _ _ _ _ ?_ count)
      intro _ equal
      subst last
      cases reaction
    | false =>
      have atLast : lastTrigger (pre ++ [last]) = some (pre.length, last) := by
        simpa using lastTrigger_of_getLast (List.getLast?_concat (l := pre) (a := last)) reaction
      rw [atLast] at trigger
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj trigger)
      rw [List.take_left' rfl]
      exact timeouts_before_snoc a pre (.received x m) y (fun _ => nofun) count

/-! ## The post-RTO RecoveryPoint across an arrival and a send -/

theorem rtoRecoveryPoint_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact rtoRecoveryPoint_snoc_quiet a tr e q
  · unfold rtoRecoveryPoint
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## A first segment handed to the layer below -/

theorem fold_snoc_deferred {β : Type} (step : β → List (Entry Msg) × Entry Msg → β)
    (init : β) (tr : List (Entry Msg)) (t : Nat) (y : UInt32) (syn : Bool) :
    (prefixes (tr ++ [.lowerDeferred t y syn])).foldl step init =
      step ((prefixes tr).foldl step init) (tr, .lowerDeferred t y syn) := by
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The same estimator against a log whose RTO state is unchanged. -/
theorem rtoEst_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : RtoEst row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (rtt : row'.rtt = row.rtt)
    (rto : (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    RtoEst row' inc' := fun f => by
  rw [rtt, rto]
  exact old (four f)

/-- Appending entries that are no sends keeps which earlier sends were sent once
(`sentOnce_snoc_iff` for a list). -/
theorem sentOnce_append_iff {a : Agreed} {tr es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) {i : Nat} (hi : i < tr.length) {s : Tx} :
    sentOnce a (tr ++ es) i s ↔ sentOnce a tr i s := by
  constructor
  · intro h j hj hji z m hzj hss y hocc hout
    apply h j (by simp only [List.length_append]; omega) hji z m
      (by rwa [List.getElem?_append_left hj])
      (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)]) y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    rw [List.take_append_of_le_length hle]
    exact hout l hl1 hl2
  · intro h j hj hji z m hzj hss y hocc hout
    have hjlt : j < tr.length := lt_of_sent_append hes hzj
    rw [List.getElem?_append_left hjlt] at hzj
    rw [List.take_append_of_le_length (Nat.le_of_lt hjlt)] at hss
    apply h j hjlt hji z m hzj hss y hocc
    intro l hl1 hl2
    have hle : l ≤ tr.length := by omega
    have h0 := hout l hl1 hl2
    rwa [List.take_append_of_le_length hle] at h0

/-- Appending an entry that is no send keeps which earlier sends were sent once. -/
theorem sentOnce_snoc_iff {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (he : ∀ z m, e ≠ .sent z m) {i : Nat} (hi : i < tr.length) {s : Tx} :
    sentOnce a (tr ++ [e]) i s ↔ sentOnce a tr i s :=
  sentOnce_append_iff (fun e' he' => by
    rw [List.mem_singleton] at he'
    rw [he']
    exact he) hi

/-- **The frame of Karn's clause.** A step that keeps an active marker, does not lower
SND.UNA, does not raise SND.MAX, keeps the timestamp option and appends entries that are no
sends: every send of the new log is one of the old log, with fewer settling entries after it
in the old log. -/
theorem karnUnsampled_frame {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (karn : row.karn.active = true → row'.karn.active = true ∧ row'.karn.seq = row.karn.seq)
    (una : row.send.una.val ≤ row'.send.una.val) (smax : row'.send.max.val ≤ row.send.max.val)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) : KarnUnsampled row' inc' := by
  intro f off i s n his hck hss hsoi hlen hne
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hilt : i < (entries inc.log).length := lt_of_sent_append hes his
  rw [List.getElem?_append_left hilt] at his
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  rw [sentOnce_append_iff hes hilt] at hsoi
  obtain ⟨act, hy⟩ := old (four f) off i s n his (by rw [flag]; exact hck) hss hsoi hlen (fun e => hne (e.append es))
  obtain ⟨active, same⟩ := karn act
  refine ⟨active, fun y hy1 hy2 hyocc hlt => ?_⟩
  rw [same] at hlt ⊢
  exact hy y (Nat.le_trans una hy1) (Nat.lt_of_lt_of_le hy2 smax) hyocc hlt

#print axioms karnUnsampled_frame

/-- A segment sent once in a log with entries appended was sent once before them. -/
theorem sentOnce_of_append {a : Agreed} {tr es : List (Entry Msg)}
    {i : Nat} (hi : i < tr.length) {s : Tx} (h : sentOnce a (tr ++ es) i s) :
    sentOnce a tr i s := by
  intro j hj hji z m hzj hss y hocc hout
  apply h j (by simp only [List.length_append]; omega) hji z m
    (by rwa [List.getElem?_append_left hj]) (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)])
    y hocc
  intro l hl1 hl2
  have hle : l ≤ tr.length := by omega
  rw [List.take_append_of_le_length hle]
  exact hout l hl1 hl2

/-- Karn's clause for explicit marker and send values (`KarnUnsampled` without the row):
the form a saved incarnation carries. -/
def KarnUnsampledAt (a : Agreed) (tr : List (Entry Msg)) (stamps : conn.Stamps) (active : Bool)
    (kseq una smax : Nat) (cookie : Bool) : Prop :=
  stamps = .Off →
    ∀ i s n, tr[i]? = some (.sent s n) →
      (cookie = false ∨ s.seg.header.flags.syn = false) →
      streamSend a (proj (tr.take i)) s.seg = true →
      sentOnce a tr i s →
      0 < s.seg.segLen →
      ¬ KarnEv a tr i →
      active = true ∧
      ∀ y : Nat, una ≤ y → y < smax →
        occupies s.seg (UInt32.ofNat y) = true → y < kseq →
        occupies s.seg (UInt32.ofNat (kseq - 1)) = true

theorem KarnUnsampled.at {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : KarnUnsampled row inc) (four : HasFourTuple row.state) :
    KarnUnsampledAt inc.agreed (entries inc.log) row.agreed.stamps row.karn.active
      row.karn.seq.val row.send.una.val row.send.max.val (inc.own.any Ev.isRebuilt) :=
  h four

/-- **The frame on explicit values.** Appending entries whose sends are resets keeps the
clause, with the marker kept while active, SND.UNA not lower and SND.MAX not higher. -/
theorem KarnUnsampledAt.append {a : Agreed} {tr es : List (Entry Msg)} {stamps : conn.Stamps}
    {active active' : Bool} {kseq kseq' una una' smax smax' : Nat}
    {cookie : Bool} (old : KarnUnsampledAt a tr stamps active kseq una smax cookie)
    (karn : active = true → active' = true ∧ kseq' = kseq)
    (hu : una ≤ una') (hm : smax' ≤ smax)
    (hes : ∀ e ∈ es, ∀ z m, e = .sent z m → z.seg.header.flags.rst = true) :
    KarnUnsampledAt a (tr ++ es) stamps active' kseq' una' smax' cookie := by
  intro off i s n his hck hss hsoi hlen hne
  have hilt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (by omega)] at his
    have hrst := hes _ (List.mem_of_getElem? his) s n rfl
    simp [streamSend, hrst] at hss
  rw [List.getElem?_append_left hilt] at his
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  obtain ⟨act, hy⟩ := old off i s n his hck hss (sentOnce_of_append hilt hsoi) hlen
    (fun e => hne (e.append es))
  obtain ⟨act', hk⟩ := karn act
  refine ⟨act', fun y hy1 hy2 hyocc hlt => ?_⟩
  rw [hk] at hlt ⊢
  exact hy y (Nat.le_trans hu hy1) (Nat.lt_of_lt_of_le hy2 hm) hyocc hlt

theorem karnUnsampled_of_at {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : HasFourTuple row.state → KarnUnsampledAt inc.agreed (entries inc.log) row.agreed.stamps
      row.karn.active row.karn.seq.val row.send.una.val row.send.max.val (inc.own.any Ev.isRebuilt)) :
    KarnUnsampled row inc :=
  h

/-- The frame with a reset appended (`KarnUnsampledAt.append`). -/
theorem karnUnsampled_frame_rst {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (karn : row.karn.active = true → row'.karn = row.karn)
    (una : row.send.una.val ≤ row'.send.una.val) (smax : row'.send.max.val ≤ row.send.max.val)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e = .sent z m → z.seg.header.flags.rst = true)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    KarnUnsampled row' inc' := by
  intro f
  have h := KarnUnsampledAt.append (es := es) (active' := row'.karn.active)
    (kseq' := row'.karn.seq.val) (una' := row'.send.una.val) (smax' := row'.send.max.val)
    (old.at (four f)) (fun act => by rw [karn act]; exact ⟨act, rfl⟩) una smax hes
  rw [← stamps, ← agreed, ← log, flag] at h
  exact h

/-- **An idle marker before the step.** With the old marker idle, every send of the old log
had a settling entry after it; a step that appends no send keeps that for every send of the
new log, whatever the new marker. -/
theorem karnUnsampled_of_old_idle {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (idle : HasFourTuple row.state → row.agreed.stamps = .Off → row.karn.active = false)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) : KarnUnsampled row' inc' := by
  intro f off i s n his hck hss hsoi hlen hne
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hilt : i < (entries inc.log).length := lt_of_sent_append hes his
  rw [List.getElem?_append_left hilt] at his
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  rw [sentOnce_append_iff hes hilt] at hsoi
  have act := (old (four f) off i s n his (by rw [flag]; exact hck) hss hsoi hlen (fun e => hne (e.append es))).1
  rw [idle (four f) off] at act
  cases act

#print axioms karnUnsampled_of_old_idle

/-- A segment sent once in a log with an entry appended was sent once before it. -/
theorem sentOnce_of_snoc {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    {i : Nat} (hi : i < tr.length) {s : Tx} (h : sentOnce a (tr ++ [e]) i s) :
    sentOnce a tr i s := by
  intro j hj hji z m hzj hss y hocc hout
  apply h j (by simp only [List.length_append, List.length_singleton]; omega) hji z m
    (by rwa [List.getElem?_append_left hj]) (by rwa [List.take_append_of_le_length (Nat.le_of_lt hj)])
    y hocc
  intro l hl1 hl2
  have hle : l ≤ tr.length := by omega
  rw [List.take_append_of_le_length hle]
  exact hout l hl1 hl2

/-- Karn's clause over a send that occupies no sequence space (an empty ACK, a reset) and
keeps the marker, SND.UNA, SND.MAX and the timestamp option. -/
theorem karnUnsampled_snoc_empty {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore} (old : KarnUnsampled row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (stamps : row'.agreed.stamps = row.agreed.stamps) (karn : row'.karn = row.karn)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more])
    (empty : tx.seg.segLen = 0)
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) : KarnUnsampled row' inc' := by
  intro f off i s n his hck hss hsoi hlen hne
  rw [stamps] at off
  rw [log] at his hss hsoi hne
  rw [agreed] at hss hsoi hne
  have hlt : i < (entries inc.log ++ [Entry.sent tx more]).length :=
    (List.getElem?_eq_some_iff.mp his).1
  simp only [List.length_append, List.length_singleton] at hlt
  rcases Nat.lt_or_ge i (entries inc.log).length with hilt | hige
  · rw [List.getElem?_append_left hilt] at his
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
    obtain ⟨act, hy⟩ := old (four f) off i s n his (by rw [flag]; exact hck) hss (sentOnce_of_snoc hilt hsoi) hlen
      (fun e => hne (e.append _))
    refine ⟨by rw [karn]; exact act, fun y hy1 hy2 hyocc hlt' => ?_⟩
    rw [karn] at hlt' ⊢
    rw [una] at hy1
    rw [smax] at hy2
    exact hy y hy1 hy2 hyocc hlt'
  · have hieq : i = (entries inc.log).length := by omega
    subst hieq
    have last : (entries inc.log ++ [Entry.sent tx more])[(entries inc.log).length]? =
        some (.sent tx more) := by simp
    rw [last] at his
    simp only [Option.some.injEq, Entry.sent.injEq] at his
    obtain ⟨rfl, rfl⟩ := his
    omega

#print axioms karnUnsampled_snoc_empty

/-- A log with no segment with text. -/
theorem lastSendLe_of_none {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : lastTextSendAt (entries inc.log) = none) : LastSendLe row inc := fun _ t0 ht => by
  rw [h] at ht; cases ht

/-- The general step: the new log's last segment with text is the old one's, or no later
than the new `last_send`; `last_send` does not move back. -/
theorem lastSendLe_of {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : LastSendLe row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (mono : row.incarnation.last_send.val ≤ row'.incarnation.last_send.val)
    (text : ∀ t0, lastTextSendAt (entries inc'.log) = some t0 →
      lastTextSendAt (entries inc.log) = some t0 ∨ t0 ≤ row'.incarnation.last_send.val) :
    LastSendLe row' inc' := fun f t0 ht => by
  rcases text t0 ht with same | le
  · exact Nat.le_trans (old (four f) t0 same) mono
  · exact le

/-- The same `last_send` against a log whose segments with text are kept. -/
theorem lastSendLe_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : LastSendLe row inc) (four : HasFourTuple row'.state → HasFourTuple row.state)
    (last : row'.incarnation.last_send = row.incarnation.last_send)
    (text : lastTextSendAt (entries inc'.log) = lastTextSendAt (entries inc.log)) :
    LastSendLe row' inc' :=
  lastSendLe_of old four (by rw [last]) (fun t0 ht => Or.inl (text ▸ ht))

/-- Appending entries with no segment sent keeps the log's last segment with text. -/
theorem lastTextSendAt_append_quiet (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Quiet e) :
    lastTextSendAt (tr ++ es) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [append_quiet_of_snoc (fun tr => txs (proj tr)) txs_snoc_quiet tr es q]

/-! ## The reaction frame

An arrival's reaction entries after its segment (an RTT sample, an urgent
report, a congestion record, a `cwndReduced`, a loss detection) are no timer
expiry, arrival or path-MTU event. Every `RowRecovery` log observer that reads
none of them is unchanged across them; a loss detection moves NewReno's
recovery end, the loss episode and the timer-resent observer, so those three
belong to the loss-entry step. -/

/-- The reaction entries of a processed arrival (`ReactEntry` of
`TcpLayerTopDataGeneralGoAckObs`, unfolded) are reaction entries. -/
theorem reaction_of_react {e : Entry Msg}
    (h : (∃ t r, e = .rtt t r) ∨ (∃ t n, e = .report t (.urgent n)) ∨
      (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨
      (∃ t y, e = .lossDetected t y)) : Reaction e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
  · exact Or.inl ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inl ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inl ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inl ⟨Or.inr ⟨t, rfl⟩, (fun _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ h => by cases h)⟩
  · exact Or.inr ⟨t, y, rfl⟩

theorem Reaction.not_timer {e : Entry Msg} (r : Reaction e) : ∀ t, e ≠ .timerExpired t := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact q.2.1
  · intro t' h; cases h

theorem Reaction.not_received {e : Entry Msg} (r : Reaction e) : ∀ x m, e ≠ .received x m := by
  rcases r with q | ⟨t, y, rfl⟩
  · rintro x m rfl
    rcases q.1 with ev | ⟨t, h⟩
    · simp [Entry.event?] at ev
    · cases h
  · intro x m h; cases h

theorem deferredRtoOrigin_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact deferredRtoOrigin_snoc_quiet a tr e q
  · unfold deferredRtoOrigin
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ourSyns_snoc_reaction (tr : List (Entry Msg)) (e : Entry Msg) (r : Reaction e) :
    ourSyns (proj (tr ++ [e])) = ourSyns (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact ourSyns_snoc_quiet tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem established_snoc_reaction (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (r : Reaction e) : established a (proj (tr ++ [e])) = established a (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact established_snoc_quiet a tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem txs_snoc_reaction (tr : List (Entry Msg)) (e : Entry Msg) (r : Reaction e) :
    txs (proj (tr ++ [e])) = txs (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact txs_snoc_quiet tr e q
  · rw [proj_snoc_none tr _ rfl]

theorem lastTextSendAt_append_reaction (tr es : List (Entry Msg)) (r : ∀ e ∈ es, Reaction e) :
    lastTextSendAt (tr ++ es) = lastTextSendAt tr := by
  unfold lastTextSendAt
  rw [append_reaction_of_snoc (fun tr => txs (proj tr)) txs_snoc_reaction tr es r]

theorem peerSyn_snoc_reaction (tr : List (Entry Msg)) (e : Entry Msg) (r : Reaction e) :
    peerSyn (proj (tr ++ [e])) = peerSyn (proj tr) := by
  rcases r with q | ⟨t, y, rfl⟩
  · exact peerSyn_snoc_quiet' tr e q
  · rw [proj_snoc_none tr _ rfl]

/-- The row parts the recovery record reads that the receive tail of a
processed arrival keeps (`heard`, `note_timestamp`, the ECN echo, `arrive_text`,
the ACK and owes bits): the send side, the congestion and cold send state, the
retransmission, Karn and RTT state, the agreement, `last_send` and the ECN
timer hold. -/
structure TailKeep {Bf Rn : Type} (row row' : conn.Conn Bf Rn) : Prop where
  send : row'.send = row.send
  cong : row'.congestion = row.congestion
  cold : row'.send_cold = row.send_cold
  retrans : row'.retrans = row.retrans
  karn : row'.karn = row.karn
  rtt : row'.rtt = row.rtt
  agreed : row'.agreed = row.agreed
  lastSend : row'.incarnation.last_send = row.incarnation.last_send
  hold : row'.ecn.timer_hold = row.ecn.timer_hold
  holdEnd : row'.ecn.hold_end = row.ecn.hold_end
  flight : row'.flight = row.flight

theorem TailKeep.trans {Bf Rn : Type} {a b c : conn.Conn Bf Rn} (h1 : TailKeep a b)
    (h2 : TailKeep b c) : TailKeep a c :=
  ⟨h2.send.trans h1.send, h2.cong.trans h1.cong, h2.cold.trans h1.cold,
    h2.retrans.trans h1.retrans, h2.karn.trans h1.karn, h2.rtt.trans h1.rtt,
    h2.agreed.trans h1.agreed, h2.lastSend.trans h1.lastSend, h2.hold.trans h1.hold,
    h2.holdEnd.trans h1.holdEnd, h2.flight.trans h1.flight⟩

#print axioms lastSendLe_of
#print axioms lastSendLe_of_same
#print axioms rtoEst_of_same
/-- **`DupIdle` across an arrival.** An ACK of new data restarts the count; any other arrival
keeps SND.UNA and SND.MAX, so with nothing outstanding after it nothing was outstanding before it
(the spec's SND.UNA = SND.NXT there): no duplicate is counted and the old count was zero. The
reaction entries after the receipt keep the count. -/
theorem DupIdle.received {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : DupIdle row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (kept : acksNew inc.agreed (proj (entries inc.log)) x = false →
      row'.send.una = row.send.una ∧ row'.send.max = row.send.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) : DupIdle row' inc' := by
  intro hf hidle
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, hlog, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react,
    dupAcks_snoc_received]
  cases hack : acksNew inc.agreed (proj (entries inc.log)) x
  · obtain ⟨hu', hm'⟩ := kept hack
    rw [hu', hm'] at hidle
    have hdup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false := by
      unfold isDuplicateAck
      simp [hu, hnxt, hidle]
    simp only [Bool.false_eq_true, ↓reduceIte, hdup]
    exact h (four' hf) hidle
  · rfl

end TcpLayerTopRowRecovery
