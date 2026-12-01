import TcpLayerTopRowSack
import TcpLayerTopRowRecovery

/-! # Producers of the pending-First rule (`TcpLayerTopRowSack.FirstOwed`)

The frame form of `FirstOwed`: a step that keeps the resend owed (or clears it), the
recovery state, SND.UNA, ISS, HighRxt, the scoreboard and SMSS, does not raise SND.NXT
outside fast recovery, and appends only quiet entries (`TcpLayerTopRowRecovery.Quiet`:
no protocol event, timeout, deferral or loss detection) keeps the rule: a quiet entry keeps
the loss episode, the duplicate-ACK count, the sending state and, while the episode is open,
the episode's resent positions. A step that owes no First, or owes the go-back from SND.UNA
outside fast recovery, holds it outright.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery (Quiet append_quiet_of_snoc lossEpisode_snoc_quiet dupAcks_snoc_quiet
  sndState_append_quiet)
open TcpLayerTopRowSack (FirstOwed)

set_option autoImplicit false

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

/-- The partial-ACK clause reads only a prefix of the log and SND.UNA after it, so any
appended run keeping the sending state keeps it. -/
theorem partial_append {a : Agreed} {tr es : List (Entry Msg)}
    (hsnd : (sndState a (proj (tr ++ es))).una = (sndState a (proj tr)).una)
    (h : ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
      (lossEpisode a (tr.take j)).1.isSome = true ∧
      acksNew a (proj (tr.take j)) r = true ∧
      (sndState a (proj (tr.take (j + 1)))).una = (sndState a (proj tr)).una) :
    ∃ j r m', j < (tr ++ es).length ∧ (tr ++ es)[j]? = some (.received r m') ∧
      (lossEpisode a ((tr ++ es).take j)).1.isSome = true ∧
      acksNew a (proj ((tr ++ es).take j)) r = true ∧
      (sndState a (proj ((tr ++ es).take (j + 1)))).una = (sndState a (proj (tr ++ es))).una := by
  obtain ⟨j, r, m', hj, hget, hep, hack, hu⟩ := h
  have t1 : (tr ++ es).take j = tr.take j := List.take_append_of_le_length (by omega)
  have t2 : (tr ++ es).take (j + 1) = tr.take (j + 1) := List.take_append_of_le_length (by omega)
  refine ⟨j, r, m', by simp; omega, by rw [List.getElem?_append_left hj]; exact hget, ?_, ?_, ?_⟩
  · rw [t1]; exact hep
  · rw [t1]; exact hack
  · rw [t2, hsnd]; exact hu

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
    (hU : row'.send.una = row.send.una) (hI : row'.send.iss = row.send.iss)
    (hM : row.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (hN : row.congestion.recovery ≠ .Fast → row'.send.next.val ≤ row.send.next.val)
    (hR : row'.send_cold.rxt = row.send_cold.rxt)
    (hS : row'.sacked = row.sacked) (hmss : row'.congestion.mss = row.congestion.mss)
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ es)
    (q : ∀ e ∈ es, Calm e)
    (hsnd : (sndState inc.agreed (proj (entries inc.log ++ es))).una =
      (sndState inc.agreed (proj (entries inc.log))).una) : FirstOwed lwE row' inc' := by
  intro four hf hiss hmax
  rw [hU, hI] at hiss
  rw [hU] at hmax
  rcases h (st four) (hres hf) hiss (hM hmax) with
    ⟨fast, hep, hfresh, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · refine Or.inl ⟨by rw [hrec]; exact fast, ?_, ?_, by rw [hR, hU]; exact hrxt, ?_⟩
    · rw [hag, hent, lossEpisode_append_calm _ _ _ q]; exact hep
    · rw [hag, hent, hU, episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh
    · rw [hag, hent, hS, hmss, hU]
      rcases hev with hd | hp | he
      · exact Or.inl (by rw [dupAcks_append_calm _ _ _ q]; exact hd)
      · exact Or.inr (Or.inl (partial_append hsnd hp))
      · exact Or.inr (Or.inr he)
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
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ es)
    (q : ∀ e ∈ es, Quiet e)
    (hsend : row'.send = row.send) (hS : row'.sacked = row.sacked)
    (hres : row'.resend = row.resend) (hrec : row'.congestion.recovery = row.congestion.recovery)
    (hR : row'.send_cold.rxt = row.send_cold.rxt) (hmss : row'.congestion.mss = row.congestion.mss) :
    TcpLayerTopRowSack.RowSackCong lwE row' inc' :=
  h.of_append st (by rw [hS]) hag hent (fun e he => (q e he).2.1)
    (fun e he x m hrx => by rcases (q e he).1 with h0 | ⟨_, h0⟩ <;> rw [hrx] at h0 <;> cases h0)
    (by rw [hsend]) (by rw [hsend]) (by rw [hS])
    (h.first_owed.frame st (by rw [hres]; exact id) hrec (by rw [hsend]) (by rw [hsend])
      (fun hm => by rw [hsend] at hm; exact hm) (fun _ => by rw [hsend]) hR hS hmss hag hent (fun e he => Calm.of_quiet (q e he))
      (congrArg (·.una) (sndState_append_quiet _ _ _ q)))

#print axioms TcpLayerTopRowSack.RowSackCong.of_quiet

/-- `isLostKept` holds at a smaller positive SMSS (a path-MTU cut): the run count does not read
SMSS, and the octets above exceed twice the smaller SMSS. -/
theorem isLostKept_mss_cut {b : List (Nat × Nat)} {d m m' y : Nat}
    (h : TcpLayerScoreboard.isLostKept b d m y = true) (hle : m' ≤ m) (hpos : m' < m → 0 < m') :
    TcpLayerScoreboard.isLostKept b d m' y = true := by
  unfold TcpLayerScoreboard.isLostKept at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) h1⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact hpos hlt
    · rw [heq]; exact h0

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
    (hU : row'.send.una = row.send.una) (hI : row'.send.iss = row.send.iss)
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
  intro four hf hiss hmax
  rw [hU, hI] at hiss
  rw [hU] at hmax
  rcases h (st four) (hres hf) hiss (hM hmax) with
    ⟨fast, hep, hfresh, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · refine Or.inl ⟨by rw [hrec]; exact fast, ?_, ?_, by rw [hR, hU]; exact hrxt, ?_⟩
    · rw [hag, hent, lossEpisode_append_calm _ _ _ q]; exact hep
    · rw [hag, hent, hU, episodeRetransmitted_append_calm _ _ _ q hep]; exact hfresh
    · rw [hag, hent, hS, hU]
      rcases hev with hd | hp | he
      · exact Or.inl (by rw [dupAcks_append_calm _ _ _ q]; exact hd)
      · exact Or.inr (Or.inl (partial_append hsnd hp))
      · exact Or.inr (Or.inr (isLostKept_mss_cut he hmss hmpos))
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
    (hU : row'.send.una = row.send.una) (hI : row'.send.iss = row.send.iss)
    (hM : row.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (hN : row.congestion.recovery ≠ .Fast → row'.send.next.val ≤ row.send.next.val)
    (hR : row'.send_cold.rxt = row.send_cold.rxt)
    (hS : row'.sacked = row.sacked) (hmss : row'.congestion.mss = row.congestion.mss)
    (hag : inc'.agreed = inc.agreed) (hent : entries inc'.log = entries inc.log ++ [.received x m])
    (hact : x.d.action ≠ .process) : FirstOwed lwE row' inc' := by
  obtain ⟨hp, hu, hacks, hdup⟩ := drop_facts inc.agreed (entries inc.log) x m hact
  intro four hf hiss hmax
  rw [hU, hI] at hiss
  rw [hU] at hmax
  rcases h (st four) (hres hf) hiss (hM hmax) with
    ⟨fast, hep, hfresh, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · have hep' : lossEpisode inc.agreed (entries inc.log ++ [.received x m]) =
        lossEpisode inc.agreed (entries inc.log) := by
      unfold lossEpisode
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (prefixes (entries inc.log)).foldl _ _ = acc
      dsimp only
      rw [hacks]
      rcases acc with ⟨_ | e, _ | w⟩ <;> simp
    refine Or.inl ⟨by rw [hrec]; exact fast, by rw [hag, hent, hep']; exact hep, ?_,
      by rw [hR, hU]; exact hrxt, ?_⟩
    · rw [hag, hent, hU]
      unfold episodeRetransmitted
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hnone : (lossEpisode inc.agreed (entries inc.log)).1.isNone = false := by
        cases h' : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rw [h'] at hep; cases hep
        | some _ => rfl
      simp only [hnone, Bool.false_eq_true, ↓reduceIte]
      exact hfresh
    · rw [hag, hent, hS, hmss, hU]
      rcases hev with hd | hpa | he
      · refine Or.inl ?_
        have hdu : dupAcks inc.agreed (entries inc.log ++ [.received x m]) =
            dupAcks inc.agreed (entries inc.log) := by
          unfold dupAcks
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          rw [hacks, hdup]
          simp
        rw [hdu]; exact hd
      · exact Or.inr (Or.inl (partial_append (by rw [hp, hu]) hpa))
      · exact Or.inr (Or.inr he)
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
    (hU : row'.send.una = row.send.una) (hI : row'.send.iss = row.send.iss)
    (hS : row'.sacked = row.sacked)
    (hkept : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ [.sent tx more]) : FirstOwed lwE row' inc' := by
  intro four hf hiss hmax
  obtain ⟨hres, hR, hrec, hmss, hN, hMx, hns, hnr⟩ := hkept hf
  rw [hU, hI] at hiss
  rw [hU, hMx] at hmax
  have hp : proj (entries inc.log ++ [.sent tx more]) = proj (entries inc.log) ++ [.sent tx] := by
    unfold proj; simp [List.filterMap_append, Entry.event?]
  have hu := sndState_una_snoc_sent_noSyn inc.agreed (proj (entries inc.log)) tx hns
  rcases h (st four) hres hiss hmax with ⟨fast, hep, hfresh, hrxt, hev⟩ | ⟨nfast, hnxt⟩
  · have hep' : lossEpisode inc.agreed (entries inc.log ++ [.sent tx more]) =
        lossEpisode inc.agreed (entries inc.log) := by
      unfold lossEpisode
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold lossEpisode at hep
      generalize (prefixes (entries inc.log)).foldl _ _ = acc at hep ⊢
      rcases acc with ⟨_ | e, w⟩
      · cases hep
      · rfl
    refine Or.inl ⟨by rw [hrec]; exact fast, by rw [hag, hent, hep']; exact hep, ?_,
      by rw [hR, hU]; exact hrxt, ?_⟩
    · rw [hag, hent, hU]
      unfold episodeRetransmitted
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hnone : (lossEpisode inc.agreed (entries inc.log)).1.isNone = false := by
        cases h' : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rw [h'] at hep; cases hep
        | some _ => rfl
      simp only [hnone, Bool.false_eq_true, ↓reduceIte]
      unfold episodeRetransmitted at hfresh
      rw [hfresh, hnr]; rfl
    · rw [hag, hent, hS, hmss, hU]
      rcases hev with hd | hpa | he
      · refine Or.inl ?_
        rw [TcpLayerTopRowRecovery.dupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h)
          (fun _ h => by cases h)]
        exact hd
      · exact Or.inr (Or.inl (partial_append (by rw [hp, hu]) hpa))
      · exact Or.inr (Or.inr he)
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
