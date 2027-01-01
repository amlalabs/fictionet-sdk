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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # Producers of the pending-First rule (`TcpLayerTopRowSack.FirstOwed`)

The frame form of `FirstOwed`: a step that keeps the resend owed (or clears it), the
recovery state, SND.UNA, ISS, HighRxt, the scoreboard and SMSS, does not raise SND.NXT
outside fast recovery, and appends only quiet entries (`TcpLayerTopRowRecovery.Quiet`:
no protocol event, timeout, deferral or loss detection) keeps the rule: a quiet entry keeps
the loss episode, the duplicate-ACK count, the sending state and, while the episode is open,
the episode's resent positions; the entry evidence (`EntryLost`) reads a prefix of the log, so
it stays while SND.UNA and the open episode stay. A step that owes no First, or owes the go-back from SND.UNA
outside fast recovery, holds it outright.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery (Quiet append_quiet_of_snoc lossEpisode_snoc_quiet dupAcks_snoc_quiet
  sndState_append_quiet)
open TcpLayerTopRowSack (FirstOwed EntryLost PartialSince)

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopRowSackFirst

/-- A log entry that is no send, receipt, retransmission timeout or loss detection: it
leaves the loss episode, the duplicate-ACK count and the episode's resent positions as
they are. -/
def Calm (e : Entry Msg) : Prop :=
  (∀ z m, e ≠ .sent z m) ∧ (∀ x m, e ≠ .received x m) ∧ (∀ t, e ≠ .timerExpired t) ∧
    (∀ t y, e ≠ .lossDetected t y)

theorem Calm.of_quiet {e : Entry Msg} (q : Quiet e) : Calm e :=
  ⟨TcpLayerTopRowRecovery.Quiet.not_sent q,
    (fun x m h => by
      subst h
      rcases q.1 with ev | ⟨t, h⟩
      · simp [Entry.event?] at ev
      · cases h),
    q.2.1, q.2.2.2⟩

theorem append_calm_of_snoc {β : Type} (f : List (Entry Msg) → β)
    (hsnoc : ∀ tr e, Calm e → f (tr ++ [e]) = f tr) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Calm e) : f (tr ++ es) = f tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx)),
      hsnoc tr e (q e List.mem_cons_self)]

theorem lossEpisode_snoc_calm (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Calm e) : lossEpisode a (tr ++ [e]) = lossEpisode a tr := by
  unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨hs, hr, ht, hl⟩ := q
  cases e with
  | sent x m => exact absurd rfl (hs x m)
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | lossDetected t y => exact absurd rfl (hl t y)
  | _ => rfl

/-- While the loss episode is open, a calm entry keeps the positions it resent. -/
theorem episodeRetransmitted_snoc_calm (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Calm e) (hep : (lossEpisode a tr).1.isSome = true) (y : UInt32) :
    episodeRetransmitted a (tr ++ [e]) y = episodeRetransmitted a tr y := by
  unfold episodeRetransmitted
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hnone : (lossEpisode a tr).1.isNone = false := by
    cases h : (lossEpisode a tr).1 with
    | none => rw [h] at hep; cases hep
    | some _ => rfl
  simp only [hnone, Bool.false_eq_true, ↓reduceIte]
  cases e with
  | sent x m => exact absurd rfl (q.1 x m)
  | _ => rfl

theorem episodeRetransmitted_append_calm (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Calm e) (hep : (lossEpisode a tr).1.isSome = true) (y : UInt32) :
    episodeRetransmitted a (tr ++ es) y = episodeRetransmitted a tr y := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    have qe := q e List.mem_cons_self
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      ih (tr ++ [e]) (fun x hx => q x (List.mem_cons_of_mem e hx))
        (by rw [lossEpisode_snoc_calm a tr e qe]; exact hep),
      episodeRetransmitted_snoc_calm a tr e qe hep y]

theorem lossEpisode_append_calm (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Calm e) : lossEpisode a (tr ++ es) = lossEpisode a tr :=
  append_calm_of_snoc (lossEpisode a) (fun tr e qe => lossEpisode_snoc_calm a tr e qe) tr es q

theorem dupAcks_append_calm (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Calm e) : dupAcks a (tr ++ es) = dupAcks a tr :=
  append_calm_of_snoc (dupAcks a)
    (fun tr e qe => TcpLayerTopRowRecovery.dupAcks_snoc_nonrx a tr e qe.2.1 qe.2.2.1) tr es q

theorem sackDupAcks_append_calm (a : Agreed) (tr es : List (Entry Msg))
    (q : ∀ e ∈ es, Calm e) : sackDupAcks a (tr ++ es) = sackDupAcks a tr :=
  TcpLayerTopRowSackDup.sackDupAcks_append_neutral a tr es
    (fun e he => ⟨(q e he).2.1, (q e he).2.2.1⟩)

/-- The partial-ACK clause reads a prefix of the log, SND.UNA now and the sends after the
ACK: an appended run that keeps SND.UNA and whose sends retransmit nothing keeps it. -/
theorem partialSince_append {a : Agreed} {tr es : List (Entry Msg)}
    (hsnd : (sndState a (proj (tr ++ es))).una = (sndState a (proj tr)).una)
    (hsent : ∀ i s n, tr.length ≤ i → (tr ++ es)[i]? = some (.sent s n) →
      ∀ y, retransmits a (proj ((tr ++ es).take i)) s.seg y = false)
    (h : PartialSince a tr) : PartialSince a (tr ++ es) := by
  obtain ⟨j, r, m', hj, hget, hep, hack, hu, hno⟩ := h
  have t1 : (tr ++ es).take j = tr.take j := List.take_append_of_le_length (by omega)
  have t2 : (tr ++ es).take (j + 1) = tr.take (j + 1) := List.take_append_of_le_length (by omega)
  refine ⟨j, r, m', by simp; omega, by rw [List.getElem?_append_left hj]; exact hget,
    by rw [t1]; exact hep, by rw [t1]; exact hack, by rw [t2, hsnd]; exact hu,
    fun i s n hji hi hgi y => ?_⟩
  by_cases hil : i < tr.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hil)]
    rw [List.getElem?_append_left hil] at hgi
    exact hno i s n hji hil hgi y
  · exact hsent i s n (Nat.le_of_not_lt hil) hgi y

/-- Calm entries are no sends. -/
theorem no_sent_of_calm {a : Agreed} {tr es : List (Entry Msg)} (q : ∀ e ∈ es, Calm e) :
    ∀ i s n, tr.length ≤ i → (tr ++ es)[i]? = some (.sent s n) →
      ∀ y, retransmits a (proj ((tr ++ es).take i)) s.seg y = false := by
  intro i s n hi hg
  rw [List.getElem?_append_right hi] at hg
  exact absurd rfl ((q _ (List.mem_of_getElem? hg)).1 s n)

/-- The entry evidence reads a prefix of the log, the episode at every later prefix and
SND.UNA now: an appended run that keeps SND.UNA and the episode open at each new prefix
keeps it. -/
theorem entryLost_append {a : Agreed} {tr es : List (Entry Msg)}
    (hsnd : (sndState a (proj (tr ++ es))).una = (sndState a (proj tr)).una)
    (hopen : ∀ j, tr.length < j → j ≤ (tr ++ es).length →
      (lossEpisode a ((tr ++ es).take j)).1.isSome = true)
    (h : EntryLost a tr) : EntryLost a (tr ++ es) := by
  obtain ⟨k, t, z, hk, hget, hnone, hall, hlost, hu⟩ := h
  have t1 : (tr ++ es).take k = tr.take k := List.take_append_of_le_length (by omega)
  refine ⟨k, t, z, by simp; omega, by rw [List.getElem?_append_left hk]; exact hget,
    by rw [t1]; exact hnone, fun j hj hle => ?_, by rw [t1, hsnd]; exact hlost,
    by rw [t1, hsnd]; exact hu⟩
  by_cases hjl : j ≤ tr.length
  · rw [List.take_append_of_le_length hjl]; exact hall j hj hjl
  · exact hopen j (by omega) hle

/-- Calm entries appended to a log whose episode is open leave it open at every new prefix. -/
theorem open_append_calm {a : Agreed} {tr es : List (Entry Msg)} (q : ∀ e ∈ es, Calm e)
    (hep : (lossEpisode a tr).1.isSome = true) :
    ∀ j, tr.length < j → j ≤ (tr ++ es).length →
      (lossEpisode a ((tr ++ es).take j)).1.isSome = true := by
  intro j hj _
  rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hj),
    lossEpisode_append_calm a tr _ (fun e he => q e (List.mem_of_mem_take he))]
  exact hep

/-- Reaction entries (records and loss detections) appended to a log whose episode is open
leave it open at every new prefix: a reaction never ends an episode. -/
theorem open_append_reaction {a : Agreed} {tr es : List (Entry Msg)}
    (react : ∀ e ∈ es, TcpLayerTopRowRecovery.Reaction e)
    (hep : (lossEpisode a tr).1.isSome = true) :
    ∀ j, tr.length < j → j ≤ (tr ++ es).length →
      (lossEpisode a ((tr ++ es).take j)).1.isSome = true := by
  intro j hj _
  rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hj)]
  cases h : (lossEpisode a (tr ++ es.take (j - tr.length))).1 with
  | some _ => rfl
  | none =>
    have hn := TcpLayerTopRowRecovery.lossEpisode_none_of_append_reaction a tr _
      (fun e he => react e (List.mem_of_mem_take he)) h
    rw [hn] at hep
    cases hep

/-- A receipt after which the episode is open, then reaction entries: open at every new
prefix. -/
theorem open_append_rx_reaction {a : Agreed} {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (react : ∀ e ∈ es, TcpLayerTopRowRecovery.Reaction e)
    (hepRx : (lossEpisode a (tr ++ [.received x m])).1.isSome = true) :
    ∀ j, tr.length < j → j ≤ (tr ++ .received x m :: es).length →
      (lossEpisode a ((tr ++ .received x m :: es).take j)).1.isSome = true := by
  intro j hj hle
  rw [show tr ++ Entry.received x m :: es = (tr ++ [Entry.received x m]) ++ es by simp] at hle ⊢
  by_cases h1 : j ≤ (tr ++ [Entry.received x m]).length
  · rw [List.take_append_of_le_length h1, List.take_of_length_le (by simp; omega)]
    exact hepRx
  · exact open_append_reaction react hepRx j (by omega) hle

/-- One entry appended: the only new prefix is the whole log. -/
theorem open_snoc {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (hep : (lossEpisode a (tr ++ [e])).1.isSome = true) :
    ∀ j, tr.length < j → j ≤ (tr ++ [e]).length →
      (lossEpisode a ((tr ++ [e]).take j)).1.isSome = true := by
  intro j hj hle
  rw [List.take_of_length_le (by simp at hle ⊢; omega)]
  exact hep

/-- **Frame.** A step that keeps every field the rule reads (it may clear the resend owed,
and outside fast recovery may lower SND.NXT, and may raise SND.MAX only past an already
outstanding SND.UNA) and appends quiet entries keeps the rule. -/
theorem _root_.TcpLayerTopRowSack.FirstOwed.frame {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : FirstOwed lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (hres : row'.resend = .First → row.resend = .First)
    (hrec : row'.congestion.recovery = row.congestion.recovery)
    (hU : row'.send.una = row.send.una)
    (hM : row.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (hN : row.congestion.recovery ≠ .Fast → row'.send.next.val ≤ row.send.next.val)
    (hR : row'.send_cold.rxt = row.send_cold.rxt)
    (hS : row'.sacked = row.sacked) (hmss : row'.congestion.mss = row.congestion.mss)
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ es)
    (q : ∀ e ∈ es, Calm e)
    (hsnd : (sndState inc.agreed (proj (entries inc.log ++ es))).una =
      (sndState inc.agreed (proj (entries inc.log))).una) : FirstOwed lwE row' inc' := by
  intro four hf hmax
  rw [hU] at hmax
  rcases h (st four) (hres hf) (hM hmax) with
    ⟨fast, hep, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · refine Or.inl ⟨by rw [hrec]; exact fast, ?_, by rw [hR, hU]; exact hrxt, ?_⟩
    · rw [hag, hent, lossEpisode_append_calm _ _ _ q]; exact hep
    · rw [hag, hent, hU]
      rcases hev with ⟨hfresh, hd | hsd | he⟩ | hp
      · refine Or.inl ⟨by rw [episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh, ?_⟩
        exact Or.inl (by rw [dupAcks_append_calm _ _ _ q]; exact hd)
      · refine Or.inl ⟨by rw [episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh, ?_⟩
        exact Or.inr (Or.inl (by rw [sackDupAcks_append_calm _ _ _ q]; exact hsd))
      · refine Or.inl ⟨by rw [episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh, ?_⟩
        exact Or.inr (Or.inr (entryLost_append hsnd (open_append_calm q hep) he))
      · exact Or.inr (partialSince_append hsnd (no_sent_of_calm q) hp)
  · refine Or.inr ⟨by rw [hrec]; exact nfast, ?_⟩
    rw [hU]
    exact Nat.le_trans (hN nfast) hnxt

#print axioms episodeRetransmitted_append_calm
#print axioms TcpLayerTopRowSack.FirstOwed.frame

/-- **Frame for the whole record.** A step that keeps the scoreboard and the send sequence
variables and every field `FirstOwed` reads, and appends quiet entries, keeps `RowSackCong`. -/
theorem _root_.TcpLayerTopRowSack.RowSackCong.of_quiet {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : TcpLayerTopRowSack.RowSackCong lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (syn : TcpLayerSackInv.Unanswered row' → TcpLayerSackInv.Unanswered row)
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ es)
    (q : ∀ e ∈ es, Quiet e)
    (hsend : row'.send = row.send) (hS : row'.sacked = row.sacked)
    (hres : row'.resend = row.resend) (hrec : row'.congestion.recovery = row.congestion.recovery)
    (hR : row'.send_cold.rxt = row.send_cold.rxt) (hmss : row'.congestion.mss = row.congestion.mss)
    (hdups : row'.send_cold.sack_dups.val ≤ row.send_cold.sack_dups.val)
    (waits : row.state = .TimeWait → row'.state = .TimeWait := by exact id) :
    TcpLayerTopRowSack.RowSackCong lwE row' inc' :=
  h.of_append st hS hag hent (fun e he => (q e he).2.1)
    (fun e he x m hrx => by rcases (q e he).1 with h0 | ⟨_, h0⟩ <;> rw [hrx] at h0 <;> cases h0)
    (by rw [hsend]) (by rw [hsend])
    (h.first_owed.frame st (by rw [hres]; exact id) hrec (by rw [hsend])
      (fun hm => by rw [hsend] at hm; exact hm) (fun _ => by rw [hsend]) hR hS hmss hag hent (fun e he => Calm.of_quiet (q e he))
      (congrArg (·.una) (sndState_append_quiet _ _ _ q)))
    hdups (fun old => old.of_same syn hsend hR hS) waits

#print axioms TcpLayerTopRowSack.RowSackCong.of_quiet

/-- **Frame across an SMSS cut.** As `FirstOwed.frame`, with SMSS lowered to a positive value
(or kept). -/
theorem _root_.TcpLayerTopRowSack.FirstOwed.frame_cut {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (h : FirstOwed lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (hres : row'.resend = .First → row.resend = .First)
    (hrec : row'.congestion.recovery = row.congestion.recovery)
    (hU : row'.send.una = row.send.una)
    (hM : row.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (hN : row.congestion.recovery ≠ .Fast → row'.send.next.val ≤ row.send.next.val)
    (hR : row'.send_cold.rxt = row.send_cold.rxt)
    (hS : row'.sacked = row.sacked)
    (hmss : row'.congestion.mss.val ≤ row.congestion.mss.val)
    (hmpos : row'.congestion.mss.val < row.congestion.mss.val → 0 < row'.congestion.mss.val)
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ es)
    (q : ∀ e ∈ es, Calm e)
    (hsnd : (sndState inc.agreed (proj (entries inc.log ++ es))).una =
      (sndState inc.agreed (proj (entries inc.log))).una) : FirstOwed lwE row' inc' := by
  intro four hf hmax
  rw [hU] at hmax
  rcases h (st four) (hres hf) (hM hmax) with
    ⟨fast, hep, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · refine Or.inl ⟨by rw [hrec]; exact fast, ?_, by rw [hR, hU]; exact hrxt, ?_⟩
    · rw [hag, hent, lossEpisode_append_calm _ _ _ q]; exact hep
    · rw [hag, hent, hU]
      rcases hev with ⟨hfresh, hd | hsd | he⟩ | hp
      · refine Or.inl ⟨by rw [episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh, ?_⟩
        exact Or.inl (by rw [dupAcks_append_calm _ _ _ q]; exact hd)
      · refine Or.inl ⟨by rw [episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh, ?_⟩
        exact Or.inr (Or.inl (by rw [sackDupAcks_append_calm _ _ _ q]; exact hsd))
      · refine Or.inl ⟨by rw [episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh, ?_⟩
        exact Or.inr (Or.inr (entryLost_append hsnd (open_append_calm q hep) he))
      · exact Or.inr (partialSince_append hsnd (no_sent_of_calm q) hp)
  · refine Or.inr ⟨by rw [hrec]; exact nfast, ?_⟩
    rw [hU]
    exact Nat.le_trans (hN nfast) hnxt

#print axioms TcpLayerTopRowSack.FirstOwed.frame_cut

/-- A receipt not processed as an ACK (`x.d.action ≠ .process`): SND.UNA stays, so it
acknowledges nothing new and is no duplicate ACK. -/
theorem drop_facts (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hact : x.d.action ≠ .process) :
    proj (tr ++ [.received x m]) = proj tr ++ [.received x] ∧
    (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una ∧
    acksNew a (proj tr) x = false ∧ isDuplicateAck a (proj tr) x = false := by
  have hp : proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hne : (x.d.action == .process) = false := beq_false_of_ne hact
  have hu := TcpLayerTopRowSackMerge.sndState_una_snoc_rx_of_not a (proj tr) x
    (by simp [hne])
  refine ⟨hp, hu, ?_, ?_⟩
  · unfold acksNew; rw [hu, TcpLayerArrive.lt32_nat]; simp
  · unfold isDuplicateAck; simp [hne]

/-- **Frame across a receipt not processed as an ACK.** As `FirstOwed.frame`, appending one
receipt with `x.d.action ≠ .process`. -/
theorem _root_.TcpLayerTopRowSack.FirstOwed.frame_drop {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (h : FirstOwed lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (hres : row'.resend = .First → row.resend = .First)
    (hrec : row'.congestion.recovery = row.congestion.recovery)
    (hU : row'.send.una = row.send.una)
    (hM : row.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (hN : row.congestion.recovery ≠ .Fast → row'.send.next.val ≤ row.send.next.val)
    (hR : row'.send_cold.rxt = row.send_cold.rxt)
    (hS : row'.sacked = row.sacked) (hmss : row'.congestion.mss = row.congestion.mss)
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ [.received x m])
    (hact : x.d.action ≠ .process) : FirstOwed lwE row' inc' := by
  obtain ⟨hp, hu, hacks, hdup⟩ := drop_facts inc.agreed (entries inc.log) x m hact
  intro four hf hmax
  rw [hU] at hmax
  rcases h (st four) (hres hf) (hM hmax) with
    ⟨fast, hep, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · have hep' : lossEpisode inc.agreed (entries inc.log ++ [.received x m]) =
        lossEpisode inc.agreed (entries inc.log) := by
      unfold lossEpisode
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (prefixes (entries inc.log)).foldl _ _ = acc
      dsimp only
      rw [hacks]
      rcases acc with ⟨_ | e, _ | w⟩ <;> simp
    have hfr : episodeRetransmitted inc.agreed (entries inc.log ++ [.received x m])
        (UInt32.ofNat row.send.una.val) =
        episodeRetransmitted inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
      unfold episodeRetransmitted
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hnone : (lossEpisode inc.agreed (entries inc.log)).1.isNone = false := by
        cases h' : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rw [h'] at hep; cases hep
        | some _ => rfl
      simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    have hdu : dupAcks inc.agreed (entries inc.log ++ [.received x m]) =
        dupAcks inc.agreed (entries inc.log) := by
      unfold dupAcks
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [hacks, hdup]
      simp
    refine Or.inl ⟨by rw [hrec]; exact fast, by rw [hag, hent, hep']; exact hep,
      by rw [hR, hU]; exact hrxt, ?_⟩
    rw [hag, hent, hU]
    rcases hev with ⟨hfresh, hd | hsd | he⟩ | hpa
    · exact Or.inl ⟨by rw [hfr]; exact hfresh, Or.inl (by rw [hdu]; exact hd)⟩
    · exact Or.inl ⟨by rw [hfr]; exact hfresh, Or.inr (Or.inl
        (by rw [TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ hact]; exact hsd))⟩
    · exact Or.inl ⟨by rw [hfr]; exact hfresh, Or.inr (Or.inr (entryLost_append (by rw [hp, hu])
        (open_snoc (by rw [hep']; exact hep)) he))⟩
    · refine Or.inr (partialSince_append (by rw [hp, hu]) (fun i s n hi hg => ?_) hpa)
      rw [List.getElem?_append_right hi] at hg
      have := List.mem_of_getElem? hg
      simp at this
  · refine Or.inr ⟨by rw [hrec]; exact nfast, ?_⟩
    rw [hU]
    exact Nat.le_trans (hN nfast) hnxt

#print axioms TcpLayerTopRowSack.FirstOwed.frame_drop

/-- A send without SYN keeps SND.UNA. -/
theorem sndState_una_snoc_sent_noSyn (a : Agreed) (p : List Event) (tx : Tx)
    (hns : tx.seg.isSyn = false) :
    (sndState a (p ++ [.sent tx])).una = (sndState a p).una := by
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  unfold sndStep; dsimp only
  split
  · rfl
  · cases hi : (sndState a p).iss with
    | some _ => rfl
    | none => simp [hns]

/-- **Across a send that leaves the first resend owed.** The send resent no outstanding
position (an empty ACK, `Conn::resend_waits`) and carried no SYN; the row keeps SND.UNA, ISS,
SND.NXT, HighRxt, the scoreboard, the recovery state and SMSS. -/
theorem _root_.TcpLayerTopRowSack.FirstOwed.after_sent {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {tx : Tx} {more : SendMore}
    (h : FirstOwed lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (hU : row'.send.una = row.send.una)
    (hS : row'.sacked = row.sacked)
    (hkept : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ [.sent tx more]) : FirstOwed lwE row' inc' := by
  intro four hf hmax
  obtain ⟨hres, hR, hrec, hmss, hN, hMx, hns, hnr⟩ := hkept hf
  rw [hU, hMx] at hmax
  have hp : proj (entries inc.log ++ [.sent tx more]) = proj (entries inc.log) ++ [.sent tx] := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hu := sndState_una_snoc_sent_noSyn inc.agreed (proj (entries inc.log)) tx hns
  rcases h (st four) hres hmax with ⟨fast, hep, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · have hep' : lossEpisode inc.agreed (entries inc.log ++ [.sent tx more]) =
        lossEpisode inc.agreed (entries inc.log) := by
      unfold lossEpisode
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold lossEpisode at hep
      generalize (prefixes (entries inc.log)).foldl _ _ = acc at hep ⊢
      rcases acc with ⟨_ | e, w⟩
      · cases hep
      · rfl
    have hfr : episodeRetransmitted inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
        false → episodeRetransmitted inc.agreed (entries inc.log ++ [.sent tx more])
        (UInt32.ofNat row.send.una.val) = false := by
      intro hfresh
      unfold episodeRetransmitted
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hnone : (lossEpisode inc.agreed (entries inc.log)).1.isNone = false := by
        cases h' : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rw [h'] at hep; cases hep
        | some _ => rfl
      simp only [hnone, Bool.false_eq_true, ↓reduceIte]
      unfold episodeRetransmitted at hfresh
      rw [hfresh, hnr]; rfl
    refine Or.inl ⟨by rw [hrec]; exact fast, by rw [hag, hent, hep']; exact hep,
      by rw [hR, hU]; exact hrxt, ?_⟩
    rw [hag, hent, hU]
    rcases hev with ⟨hfresh, hd | hsd | he⟩ | hpa
    · refine Or.inl ⟨hfr hfresh, Or.inl ?_⟩
      rw [TcpLayerTopRowRecovery.dupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h)
        (fun _ h => by cases h)]
      exact hd
    · refine Or.inl ⟨hfr hfresh, Or.inr (Or.inl ?_)⟩
      rw [TcpLayerTopRowSackDup.sackDupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h)
        (fun _ h => by cases h)]
      exact hsd
    · exact Or.inl ⟨hfr hfresh, Or.inr (Or.inr (entryLost_append (by rw [hp, hu])
        (open_snoc (by rw [hep']; exact hep)) he))⟩
    · refine Or.inr (partialSince_append (by rw [hp, hu]) (fun i s n hi hg y => ?_) hpa)
      have hlen : i = (entries inc.log).length := by
        have := (List.getElem?_eq_some_iff.mp hg).1
        simp at this; omega
      subst hlen
      rw [List.getElem?_append_right (Nat.le_refl _)] at hg
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hg
      obtain ⟨rfl, -⟩ := hg
      rw [List.take_left' rfl]
      exact hnr y
  · refine Or.inr ⟨by rw [hrec]; exact nfast, ?_⟩
    rw [hU, hN]
    exact hnxt

#print axioms TcpLayerTopRowSack.FirstOwed.after_sent

/-- A segment occupying no sequence space resends nothing. -/
theorem retransmits_of_segLen_zero {a : Agreed} {p : List Event} {s : Segment} (y : UInt32)
    (h : s.segLen = 0) : retransmits a p s y = false := by
  unfold retransmits occupies
  rw [h]
  have h0 : TcpProtoSpec.inRange32 s.header.seq 0 y = false := by
    unfold TcpProtoSpec.inRange32
    generalize SerialArithmetic.distance _ _ _ = o
    cases o <;> simp
  rw [h0]
  simp

end TcpLayerTopRowSackFirst
