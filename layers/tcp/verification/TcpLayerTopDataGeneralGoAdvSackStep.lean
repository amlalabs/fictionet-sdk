import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopDataGeneralGoReactCongSackEntryStep

/-! # The SACK entry on an advancing ACK: the loss evidence (`TcpLayerTopDataGeneralGoAdvSackStep`)

An advancing ACK whose ACK check moves SND.UNA to SEG.ACK and then enters fast recovery
(`advEntered`, RFC 6675 section 5) is followed in the endpoint log by the loss detection of the
octet at the new SND.UNA (`entryReaction`). This module proves the evidence that loss detection
needs, independent of the congestion record before it (the open board QUESTION of
CLAUDE-adv-sack-step, 2026-11-29 10:40):

* `assemble_prune_below_keep`, `runs_prune_board`: `Runs::prune_below` at the new SND.UNA keeps
  every run that starts above it as it was and every covered octet at or above it, and leaves
  the dropped marker.
* `sackedBlocks_snoc_adv`: the spec's SACK history after a processed advancing ACK (the
  arrival's valid blocks appended, then the blocks ending at or below the new SND.UNA dropped).
* `histOk_prune`: the history clause `HistOk` carried from the old SND.UNA to the new one.
* `adv_entry_sack_lost`: RFC 6675 `IsLost(SND.UNA)` after the receive (with any entries after it
  that are neither arrivals nor timeouts), and SACK agreed, from the scoreboard the ACK check
  leaves (`arrive_ack_with_hold_sack`: the blocks ingested against the old SND.UNA, then pruned
  below the new one) and the entry's lost edge (`adv_entry_row`'s `SackEntryCong`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk)
open TcpLayerTopRowSackMerge (seqOff seqOff_eq seqOff_rebase)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoAdvSackStep

/-! ## `prune_below` keeps what lies at or above the new SND.UNA -/

/-- Membership in a run slice's board, by index. -/
theorem mem_boardOf_iff {rs : Slice assemble.Run} {n : Usize} (hn : n.val ≤ rs.val.length)
    (q : Nat × Nat) :
    q ∈ boardOf rs n ↔ ∃ (i : Nat) (hi : i < n.val),
      q = ((rs.val[i]'(Nat.lt_of_lt_of_le hi hn)).start.val,
        (rs.val[i]'(Nat.lt_of_lt_of_le hi hn)).«end».val) := by
  constructor
  · intro hq
    rw [List.mem_iff_getElem] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    simp only [List.length_map, List.length_take, Nat.min_eq_left hn] at hi
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [Nat.min_eq_left hn, hi], by simp⟩

/-- **Prune, what it keeps (slice level).** A run `prune_below` leaves that starts above `ack`
is a run it was given (only the first kept run can be cut, and then it starts at `ack`), and
an octet at or above `ack` covered before is covered after (a run ending at or below `ack` is
all below it). -/
theorem assemble_prune_below_keep {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok (left, rows')) :
    (∀ q ∈ boardOf rows' left, ack.val < q.1 → q ∈ boardOf rows len) ∧
    (∀ p, ack.val ≤ p → TcpLayerTopDataRunsMem.inBoard (boardOf rows len) p →
      TcpLayerTopDataRunsMem.inBoard (boardOf rows' left) p) := by
  have hlen' := (TcpLayerSackInv.assemble_prune_below_inv hok h).2.le_len
  have hle := hok.le_len
  unfold assemble.prune_below at h
  obtain ⟨drop, hloop, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨-, hdrop_le, hbelow, -⟩ :=
    TcpLayerSackInv.prune_below_loop_ok len.val (by simp) (Nat.zero_le _)
      (fun _ hm _ => by simp at hm) hloop
  obtain ⟨⟨left1, rows1⟩, hrem, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨hleft1, hlen1, -, hs1⟩ := TcpLayerSackInv.remove_ok hrem
  have shifted : ∀ k (hk : k < left1.val) (hl1 : k < rows1.val.length),
      rows1.val[k]'hl1 = rows.val[k + drop.val]'(by omega) := fun k hk hl1 =>
    hs1 k (Nat.zero_le _) (by omega) hl1 (by omega)
  -- every kept run is the run `drop` places on, its start possibly raised to `ack`
  have hchar : left.val = left1.val ∧ rows'.val.length = rows1.val.length ∧
      ∀ j (hj : j < left1.val) (hl : j < rows'.val.length),
        (rows'.val[j]'hl).«end» = (rows.val[j + drop.val]'(by omega)).«end» ∧
        ((rows'.val[j]'hl).start = (rows.val[j + drop.val]'(by omega)).start ∨
          ((rows'.val[j]'hl).start = ack ∧
            (rows.val[j + drop.val]'(by omega)).start.val < ack.val)) := by
    change (if left1 > 0#usize then _ else _) = _ at h
    split at h
    · rename_i hpos
      have hposv : 0 < left1.val := hpos
      obtain ⟨r, hr, h⟩ := TcpLayerArrive.bind_ok_inv h
      obtain ⟨h0_lt, hr_eq⟩ := TcpLayerScoreboard.slice_index_ok rows1 0#usize r hr
      split at h
      · rename_i hlt0
        have hlt0v : r.start.val < ack.val := hlt0
        obtain ⟨⟨r1, back⟩, hmut, h⟩ := TcpLayerArrive.bind_ok_inv h
        unfold Slice.index_mut_usize at hmut
        obtain ⟨x, hx, hmut⟩ := TcpLayerArrive.bind_ok_inv hmut
        rw [hr] at hx
        obtain rfl := TcpLayerArrive.ok_inj hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hmut)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
        have hval : (Slice.set rows1 0#usize { r with start := ack }).val =
            rows1.val.set 0 { r with start := ack } := Slice.set_val_eq _ _ _
        refine ⟨rfl, by simp [hval], fun j hj hl => ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          have e0 := shifted 0 hj h0_lt
          have hr0 : r = rows1.val[0]'h0_lt := hr_eq
          simp only [hval, List.getElem_set_self]
          rw [hr0, e0] at hlt0v ⊢
          simp only [Nat.zero_add] at hlt0v
          simp [hlt0v]
        · simp only [hval, List.getElem_set_ne (by omega : 0 ≠ j)]
          rw [shifted j hj (by omega)]
          exact ⟨rfl, Or.inl rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
        refine ⟨rfl, rfl, fun j hj hl => ?_⟩
        rw [shifted j hj hl]
        exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
      refine ⟨rfl, rfl, fun j hj hl => ?_⟩
      rw [shifted j hj hl]
      exact ⟨rfl, Or.inl rfl⟩
  obtain ⟨hleq, hlen'eq, hrun⟩ := hchar
  refine ⟨fun q hq hgt => ?_, fun p hp hin => ?_⟩
  · rw [mem_boardOf_iff hlen'] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    rw [hleq] at hj
    obtain ⟨he, hs | ⟨hs, -⟩⟩ := hrun j hj (by omega)
    · rw [mem_boardOf_iff hle]
      exact ⟨j + drop.val, by omega, by rw [he, hs]⟩
    · exfalso
      dsimp only at hgt
      rw [hs] at hgt
      exact Nat.lt_irrefl _ hgt
  · rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hle] at hin
    rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hlen']
    obtain ⟨i, hi, h1, h2⟩ := hin
    have hdi : drop.val ≤ i := by
      by_contra hlt
      have := hbelow i (by omega) (by omega)
      omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + drop.val := ⟨i - drop.val, by omega⟩
    obtain ⟨he, hs⟩ := hrun j (by omega) (by omega)
    refine ⟨j, by rw [hleq]; omega, ?_⟩
    dsimp only at h1 h2 ⊢
    rcases hs with hs | ⟨hs, -⟩
    · rw [hs, he]; exact ⟨h1, h2⟩
    · rw [hs, he]; exact ⟨hp, h2⟩

#print axioms assemble_prune_below_keep

variable {E : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **Prune, board level.** `Runs::prune_below` at `ack` (with SND.UNA `U ≤ ack`): the runs it
leaves meet the run invariant from `ack`, the dropped marker is kept, a run starting above
`ack` is an old run, and an octet at or above `ack` that was covered stays covered. -/
theorem runs_prune_board (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E} {ack : U64}
    {U M : Nat} (hinv : RunsInv lw r U M) (hUa : U ≤ ack.val)
    (h : assemble.Runs.prune_below eR eM r ack = ok r') :
    RunsInv lw r' ack.val M ∧ r'.dropped = r.dropped ∧
    (∀ q ∈ boardOf (lw.view r'.rows) r'.len, ack.val < q.1 →
      q ∈ boardOf (lw.view r.rows) r.len) ∧
    (∀ p, ack.val ≤ p → (∃ q ∈ boardOf (lw.view r.rows) r.len, q.1 ≤ p ∧ p < q.2) →
      ∃ q ∈ boardOf (lw.view r'.rows) r'.len, q.1 ≤ p ∧ p < q.2) := by
  have hinv' := (TcpLayerSackInv.runs_prune_below_inv lw r r' ack U M hinv h).1
  rw [Nat.max_eq_right hUa] at hinv'
  unfold assemble.Runs.prune_below at h
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  rw [hmut, bind_ok] at h
  obtain ⟨⟨left, s1⟩, hp, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain rfl := TcpLayerArrive.ok_inj h
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  obtain ⟨hlen_eq, -⟩ := TcpLayerSackInv.assemble_prune_below_inv hok hp
  have hlen_eq' : s1.length = (lw.view r.rows).length := by
    simpa [Slice.length] using hlen_eq
  have hv : lw.view (back s1) = s1 := hback s1 hlen_eq'
  obtain ⟨hkeep, hhold⟩ := assemble_prune_below_keep hok hp
  refine ⟨hinv', rfl, fun q hq hgt => ?_, fun p hpa hin => ?_⟩
  · change q ∈ boardOf (lw.view (back s1)) left at hq
    rw [hv] at hq
    exact hkeep q hq hgt
  · have h2 := hhold p hpa hin
    change TcpLayerTopDataRunsMem.inBoard (boardOf (lw.view (back s1)) left) p
    rw [hv]
    exact h2

#print axioms runs_prune_board

/-! ## The spec's SACK history across an advancing ACK -/

/-- **The spec's history across a processed ACK that moves SND.UNA to `U'`**: the arrival's
blocks valid against the send state before it (when SACK is agreed) are appended, then the
blocks ending at or below `U'` are dropped (`sackHistStep`). -/
theorem sackedBlocks_snoc_adv (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {U M U' : Nat} (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (huna : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna' : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U') :
    sackedBlocksSinceRto a (tr ++ [.received x m]) =
      (sackedBlocksSinceRto a tr ++
        (if sackAgreed (proj tr) then
          x.seg.sackValues.flatten.filter (TcpLayerTopRowSackNative.specValid U M) else [])).filter
        (fun b => lt32 (UInt32.ofNat U') b.right) := by
  rw [sackedBlocksSinceRto_snoc]
  simp only [sackHistStep, hact, hack, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [huna', huna, hnxt]
  rfl

/-- `lt32` from `UInt32.ofNat U` as the offset from `U`. -/
theorem lt32_ofNat_iff (U : Nat) (v : UInt32) :
    lt32 (UInt32.ofNat U) v = true ↔ 0 < seqOff U v ∧ seqOff U v < 2147483648 :=
  TcpProtoSpec.SendStream.lt32_iff _ _

/-- **`HistOk` from the old SND.UNA `U` to the new one `U'`** (`U ≤ U' ≤ M`): the history with
the blocks ending at or below `U'` dropped against the pruned board (`hkeep`, `hold_ge`, as
`runs_prune_board` gives them), with the same dropped marker. -/
theorem histOk_prune {U U' M D : Nat} {b b' : List (Nat × Nat)} {H : List SackBlock}
    (hUU : U ≤ U') (hU'M : U' ≤ M) (hspan : M - U < 2147483648)
    (hok : TcpLayerTopRowSackNative.HistOk U M D b H)
    (hkeep : ∀ q ∈ b', U' < q.1 → q ∈ b)
    (hold_ge : ∀ p, U' ≤ p → (∃ q ∈ b, q.1 ≤ p ∧ p < q.2) → ∃ q ∈ b', q.1 ≤ p ∧ p < q.2) :
    TcpLayerTopRowSackNative.HistOk U' M D b'
      (H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right)) := by
  have hsub : ∀ blk ∈ H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right),
      blk ∈ H ∧ U' < U + seqOff U blk.right := by
    intro blk hb
    obtain ⟨hb, hlt⟩ := List.mem_filter.mp hb
    refine ⟨hb, ?_⟩
    have hr := hok.right blk hb
    rw [lt32_ofNat_iff] at hlt
    by_contra hle
    have hv : blk.right.toNat < 4294967296 := blk.right.toBitVec.isLt
    have e1 := seqOff_eq U' blk.right
    have e2 := seqOff_eq U blk.right
    omega
  have hH' : ∀ blk ∈ H, U' < U + seqOff U blk.right →
      blk ∈ H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right) := by
    intro blk hb hpast
    refine List.mem_filter.mpr ⟨hb, ?_⟩
    rw [lt32_ofNat_iff, seqOff_rebase blk.right hUU (by omega)]
    have := hok.right blk hb
    omega
  exact ⟨TcpLayerTopRowSack.right_after_prune hUU hU'M hsub hok.right,
    TcpLayerTopRowSack.above_after_prune hUU hkeep hH' hok.above,
    TcpLayerTopRowSack.hist_after_prune hUU hU'M hspan hold_ge hsub hok.right hok.hist⟩

#print axioms sackedBlocks_snoc_adv
#print axioms histOk_prune

/-! ## `IsLost(SND.UNA)` after an advancing ACK that takes the SACK entry -/

variable {B : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}

/-- **RFC 6675 `IsLost(SND.UNA)` after an advancing ACK that takes the SACK entry**
(`advEntered`; any of the six open states). The ACK check ingests the arrival's SACK blocks
against the old SND.UNA and prunes the scoreboard below SEG.ACK (`arrive_ack_with_hold_sack`);
the entry fired on that scoreboard above the new SND.UNA (`adv_entry_row`'s `SackEntryCong`:
`lost_edge` past SEG.ACK). The row's history clause (`hsc`) carried through the ingest
(`ingest_sack_blocks_hist`, the blocks read: `sack_read_added`) and the prune (`histOk_prune`)
reads that edge in the spec's history after the receive (`sackedBlocks_snoc_adv`), and entries
after it that are no arrival and no timeout (`hs`, e.g. an RTT sample and an urgent report)
keep it: `sack_lost_of_edge`. `pc` is the congestion record in force there, with the row's
SMSS. -/
theorem adv_entry_sack_lost (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ds : fictionet_proto_tcp.segment.Summary} {ack : U64} {step : arrive.Step}
    {hs : List (Entry Msg)} {pc : CongestionVars}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hsT : ∀ e ∈ hs, ∀ t, e ≠ .timerExpired t)
    (hsR : ∀ e ∈ hs, ∀ x' m', e = .received x' m' → x'.d.action ≠ .process)
    (hprojH : proj hs = [])
    (hcong : congestionNow (entries inc.log ++ Entry.received x m :: hs) = some pc)
    (hsmss : pc.smss = c.congestion.mss.val) :
    sackAgreed (inc.proto ++ [.received x]) = true ∧
      sackIsLost inc.agreed (entries inc.log ++ Entry.received x m :: hs)
        (UInt32.ofNat ack.val) = true := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by
    have := env.flight_le; omega
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; omega
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    have hlt : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
    rw [(hm.snd_sync hft hlt).1]; rfl
  -- the row the SACK check ran on, and its lost edge past SEG.ACK
  obtain ⟨-, -, -, -, -, -, hackmax, -, -, -, -, -, xr, xuna, -, xsk, xmss, sec, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim
      env.cong notSynReceived hntw hiu env.next_lim env.send_shift hgo hlift hadv hle
      env.cold hsum hent
  obtain ⟨-, -, -, ⟨edge, hedge0, hedgeLt⟩, -⟩ := sec
  have hedge : assemble.Runs.lost_edge eR eM c2.sacked c.congestion.mss = ok edge := by
    rw [xsk, ← xmss]; exact hedge0
  rw [xuna] at hedgeLt
  -- the scoreboard the ACK check leaves: ingested against SND.UNA, pruned below SEG.ACK
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    have := env.flight_le
    rcases System.Platform.numBits_eq with hn | hn <;>
      simp only [UScalarTy.numBits, hn] <;> omega
  obtain ⟨-, -, -, -, -, -, row, sk1, hrs, hru, hrm, hing, -, hpr⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack iR iM eR eM lwB lwE c seg sack
      sack_len ack hlift ⟨by omega, hle⟩ env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; omega) env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) hlim env.next_lim env.send_shift env.cong env.rtt_valid
      env.rtt_bounded hflight hgo
  -- the blocks read, against the spec's history step
  obtain ⟨hlen, hadd0, hnone0⟩ := TcpLayerTopDataGeneralGoReactCong.sack_read_added lwB lwE hm hft
    hnss hntw hiss hrep hsackArg
  set added : List SackBlock := (if sackAgreed inc.proto then
      x.seg.sackValues.flatten.filter
        (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) with hadded
  have hok0 : TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len)
      (sackedBlocksSinceRto inc.agreed (entries inc.log)) :=
    ⟨hsc.sack_right hft, hsc.sack_above hft, hsc.sack_hist hft⟩
  have hing1 : RunsInv lwE sk1 c.send.una.val c.send.max.val ∧
      TcpLayerTopRowSackNative.HistOk c.send.una.val c.send.max.val sk1.dropped.val
        (boardOf (lwE.view sk1.rows) sk1.len)
        (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added) := by
    rcases hing with ⟨hg, rfl⟩ | ⟨hg, inspect, learned, c1, hrun, rfl⟩
    · have why : ¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off := by
        cases hsk : c.agreed.sack
        · exact Or.inr rfl
        · rw [hsk] at hg
          left
          intro hpos
          simp [hpos] at hg
      rw [hnone0 why, List.append_nil]
      exact ⟨env.sacked, hok0⟩
    · have on : c.agreed.sack = conn.Sack.On := by
        cases hsk : c.agreed.sack
        · rw [hsk] at hg; simp at hg
        · rfl
      have hinvR : RunsInv lwE row.sacked row.send.una.val row.send.max.val := by
        rw [hrs, hru, hrm]; exact env.sacked
      have hokR : TcpLayerTopRowSackNative.HistOk row.send.una.val row.send.max.val
          row.sacked.dropped.val (boardOf (lwE.view row.sacked.rows) row.sacked.len)
          (sackedBlocksSinceRto inc.agreed (entries inc.log)) := by
        rw [hrs, hru, hrm]; exact hok0
      obtain ⟨-, hinv', hok', -⟩ := TcpLayerTopRowSackNative.ingest_sack_blocks_hist iR iM lwE row c1
        sack sack_len inspect hrun hlen hinvR (by rw [hru]; exact hU) (by rw [hru]; exact hlim)
        (by rw [hru, hrm]; exact env.una_le_max) (by rw [hru, hrm]; exact hspan) hokR
      rw [hru, hrm] at hinv' hok'
      rw [hadd0 on] at hok'
      exact ⟨hinv', hok'⟩
  obtain ⟨hinv1, hok1⟩ := hing1
  -- the prune below SEG.ACK (or a board already empty)
  have hprune : RunsInv lwE c2.sacked ack.val c.send.max.val ∧ c2.sacked.dropped = sk1.dropped ∧
      (∀ q ∈ boardOf (lwE.view c2.sacked.rows) c2.sacked.len, ack.val < q.1 →
        q ∈ boardOf (lwE.view sk1.rows) sk1.len) ∧
      (∀ p, ack.val ≤ p → (∃ q ∈ boardOf (lwE.view sk1.rows) sk1.len, q.1 ≤ p ∧ p < q.2) →
        ∃ q ∈ boardOf (lwE.view c2.sacked.rows) c2.sacked.len, q.1 ≤ p ∧ p < q.2) := by
    rcases hpr hadv with hp | ⟨heq, hz⟩
    · exact runs_prune_board lwE hinv1 (Nat.le_of_lt hadv) hp
    · have hb0 : boardOf (lwE.view sk1.rows) sk1.len = [] := by
        simp [TcpLayerSackInv.boardOf, hz]
      rw [heq]
      refine ⟨⟨hinv1.len_le, ?_, fun q hq => by rw [hb0] at hq; cases hq⟩, rfl,
        fun q hq _ => hq, fun p _ hin => hin⟩
      have := hinv1.apart
      rw [hb0] at this ⊢
      exact this
  obtain ⟨hinv2, hdrop, hkeep, hhold⟩ := hprune
  have hok2 := histOk_prune (Nat.le_of_lt hadv) hle hspan hok1 hkeep hhold
  rw [← hdrop] at hok2
  -- the spec's history after the receive and the entries after it
  have hprojRx : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  have hsplit : entries inc.log ++ Entry.received x m :: hs =
      (entries inc.log ++ [Entry.received x m]) ++ hs := by simp
  have hprojFull : proj (entries inc.log ++ Entry.received x m :: hs) =
      inc.proto ++ [.received x] := by
    rw [hsplit, TcpLayerTopDataRfc.proj_append, hprojH, List.append_nil, hprojRx]
  have hhist : sackedBlocksSinceRto inc.agreed (entries inc.log ++ Entry.received x m :: hs) =
      (sackedBlocksSinceRto inc.agreed (entries inc.log) ++ added).filter
        (fun b => lt32 (UInt32.ofNat ack.val) b.right) := by
    rw [hsplit, TcpLayerTopRowSack.sackedBlocks_append _ _ _ hsT hsR]
    exact sackedBlocks_snoc_adv inc.agreed (entries inc.log) x m hact hack env.snd_una
      env.snd_nxt huna'
  have hsAfter := TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have hol : outstanding (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: hs)))
      (UInt32.ofNat ack.val) = true := by
    rw [hprojFull]
    exact TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ (by rw [hsAfter.1]; exact hiss)
      huna' (by rw [hsAfter.2]; exact env.snd_nxt) hackmax (by have := env.flight_le; omega)
  have hnxt : (sndState inc.agreed (proj (entries inc.log ++ Entry.received x m :: hs))).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [hprojFull, hsAfter.2]; exact env.snd_nxt
  obtain ⟨hsa, hsl⟩ := TcpLayerTopRowSackMerge.sack_lost_of_edge lwE c2.sacked hedge inc.agreed
    (entries inc.log ++ Entry.received x m :: hs) hedgeLt hinv2 hol hnxt hcong hsmss hle
    (by omega) (by rw [hhist]; exact hok2.right) (by rw [hhist]; exact hok2.above)
    (by rw [hhist]; exact hok2.hist)
  rw [hprojFull] at hsa
  exact ⟨hsa, hsl⟩

#print axioms adv_entry_sack_lost


/-! ## The loss reaction of the SACK entry on an advancing ACK -/

section Step

open TcpLayerTopDataGeneralGoReact (ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (burstEs)
open TcpLayerTopDataGeneralGoAdvCong (headEs Neutral Quiet3 headEs_quiet3 lossEpisode_append_neutral
  rtoRecoveryPoint_append_neutral lastCall_append_noUser)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataProcBurst (optEntry optCwnd)

/-- A congestion record keeps the sender's segment size cap: it is not an event, a user call or
a receive. -/
theorem smssCap_snoc_congestion {M : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t : Nat) (cv : CongestionVars) :
    smssCap lcfg net a (tr ++ [.congestion t cv]) = smssCap lcfg net a tr := by
  have hproj : proj (tr ++ [.congestion t cv]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hlast {α : Type} (f : UserCall → Option α) :
      lastCall (tr ++ [.congestion t cv]) f = lastCall tr f := by
    simp [lastCall, List.reverse_append]
  have hroutes : returnRoutes (tr ++ [.congestion t cv]) = returnRoutes tr := by
    simp [returnRoutes, List.filterMap_append]
  simp only [smssCap, hproj, routeOptionFloor, userRoute, hlast, hroutes]

/-- Reaction entries keep the fast-retransmit reading of a loss notification. -/
theorem fastRetransmitLoss_append_reactions {M : Type} (a : Agreed) (tr es : List (Entry M))
    (t : Nat) (y : UInt32) (h : ∀ e ∈ es, e.isReaction = true) :
    fastRetransmitLoss a (tr ++ es) t y = fastRetransmitLoss a tr t y := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, fastRetransmitLoss_snoc_reaction _ _ _ _ _
      (h e (List.mem_append_right _ (List.mem_singleton_self e)))]
    exact ih (fun e' he' => h e' (List.mem_append_left _ he'))

/-- The loss threshold does not grow when octets are taken off the flight. -/
theorem lossThresholdFor_sub_le (b : Bool) (f d mm : Nat) :
    lossThresholdFor b (f - d) mm ≤ lossThresholdFor b f mm := by
  unfold lossThresholdFor lossThreshold
  split
  · exact max_le_max (Nat.div_le_div_right (Nat.mul_le_mul_left 7 (Nat.sub_le f d))) le_rfl
  · exact max_le_max (Nat.div_le_div_right (Nat.sub_le f d)) le_rfl

/-- **The SACK entry on an advancing ACK justifies its loss reaction** (RFC 6675 sections 5 and
5.1, RFC 6582 section 4.2). The ACK check moves SND.UNA to SEG.ACK and then enters fast recovery
(`advEntered`); the receive's burst carries the congestion record of the values just before the
entry (`recovery_exit`, RULING 2026-11-29 10:47:51), then the record enters `entryReaction`:
the loss of the octet at the new SND.UNA and the entry's congestion values. The loss evidence is
`IsLost(SND.UNA)` (`adv_entry_sack_lost`); the ACK covers any recovery point, so no loss episode
and no post-RTO recovery point remains; the step's bounds are `SackEntryCong` against the row the
entry ran on (`adv_entry_row`), whose values are exactly the record's, with the repeated-loss cap
when SND.UNA lies in the previous loss window (`adv_prev_loss` outside fast recovery,
`adv_prev_loss_finish` after a full ACK). Any open data state; `hfin` places our FIN, if sent,
at the last octet before SND.MAX. -/
theorem adv_sack_entry_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ds : fictionet_proto_tcp.segment.Summary} {ack : U64} {step : arrive.Step}
    {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2))
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack)
    (hsc : TcpLayerTopRowSack.RowSackCong lwE c inc)
    (hrep : TcpSegmentRfc.Rep ds x.seg.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hfin : ∀ at' : U64, c.send.fin = .Sent at' → at'.val + 1 = c.send.max.val)
    (hc'una : c'.send.una = ack) (hc'cong : c'.congestion = c2.congestion)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ t) (hxt : x.t ≤ t)
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs t optRtt optUrg
        (c2.recovery_exit.map fun r => (⟨r.cwnd.val, r.ssthresh.val, r.mss.val⟩ : CongestionVars))
        false)
      (TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t reduced) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hfl := env.flight_le
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hsum : c.congestion.recovery = .Fast →
      ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
    intro hF
    have := env.max_lim
    have := hsaved hF
    have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
    omega
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hm.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)).1]; rfl
  -- the ACK check keeps the controller
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c3, selected, liftAck, -, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c seg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨-, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  rw [hlift] at liftAck
  have hack' : ack = ack' := TcpLayerArrive.ok_inj liftAck
  subst hack'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, alg3, -⟩ := inside ⟨by omega, hle⟩
  have halg2 : c2.settings.algorithm = c.settings.algorithm := by rw [sameRow]; exact alg3
  -- the row the SACK entry ran on: its values are the burst's congestion record
  obtain ⟨-, hmss2, -, -, -, hcov, hackmax, -, -, hFast, hOpen, -, xr, xuna, xmax, -, xmss, sec,
      xps, xpe, xexit, xset⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_entry_row (iR := iR) (iM := iM) lwE env.sacked hlim
      env.cong notSynReceived hntw hiu env.next_lim env.send_shift hgo hlift hadv hle
      env.cold hsum hent
  obtain ⟨-, -, -, -, -, s6, -, s8, s9, s10⟩ := sec
  have xalg : xr.settings.algorithm = c.settings.algorithm := by rw [← xset]; exact halg2
  set pcX : CongestionVars :=
    ⟨xr.congestion.cwnd.val, xr.congestion.ssthresh.val, xr.congestion.mss.val⟩ with hpcX
  have hexit : (c2.recovery_exit.map fun r =>
      (⟨r.cwnd.val, r.ssthresh.val, r.mss.val⟩ : CongestionVars)) = some pcX := by
    rw [xexit]; rfl
  have hburst : burstEs t optRtt optUrg (some pcX) false =
      headEs t optRtt optUrg ++ [Entry.congestion t pcX] := by
    cases optRtt <;> cases optUrg <;> rfl
  have hsplitRs : TcpLayerTopDataGeneralGoAdvCongCc.entryReaction c' t reduced =
      Entry.lossDetected t (UInt32.ofNat ack.val) ::
        (optEntry (some (⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val,
          c2.congestion.mss.val⟩ : CongestionVars)) (Entry.congestion t) ++ optCwnd reduced t) := by
    unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction
    rw [hc'una, hc'cong]; rfl
  rw [hexit, hburst, hsplitRs]
  intro htr hnp
  -- the log after the receive and its burst
  have hTneu : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)), Neutral e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1.neutral
    · rw [List.mem_singleton] at he
      exact (show Quiet3 e from Or.inr (Or.inr ⟨t, pcX, he⟩)).neutral
  have hT1 : (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = (entries inc.log ++ [Entry.received x m]) ++ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)) := by simp
  have hT2 : (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
      [Entry.congestion t pcX] := by simp
  have hprojT : proj (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)) = [] := by
    cases optRtt <;> cases optUrg <;> rfl
  have hrxProj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [.received x] :=
    TcpLayerTopDataRfcRx.proj_snoc_received _ _ _
  have hproj : proj (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = inc.proto ++ [.received x] := by
    rw [hT1, TcpLayerTopDataRfc.proj_append, hprojT, List.append_nil, hrxProj]
  have htime' : ∀ y ∈ (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))), y.time ≤ t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxt
    rcases List.mem_append.mp hy with hy | hy
    · have hH : ∀ e ∈ (headEs t optRtt optUrg : List (Entry Msg)), e.time = t := by
        cases optRtt <;> cases optUrg <;> simp [headEs, optEntry, Entry.time]
      exact (hH y hy).le
    · rw [List.mem_singleton] at hy
      subst hy; simp [Entry.time]
  have hended : ended (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hm.not_ended]; simp [hact]
  have hawait : awaitingRstClose (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
  have habort : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false :=
    TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _
  -- our FIN, if sent, is the last octet before SND.MAX: SEG.ACK below SND.MAX leaves it unacked
  have hofa : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
    unfold ourFinAcked
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourFinSeq_snoc_received_open, huna']
    cases hf : c.send.fin with
    | None => rw [(hm.fin_sent_iff hft).2 (Or.inl hf)]
    | Queued => rw [(hm.fin_sent_iff hft).2 (Or.inr hf)]
    | Sent at' =>
      rw [(hm.fin_sent_iff hft).1 at' hf]
      have h1 := hfin at' hf
      exact TcpLayerTopDataGeneralGoAdvCongCc.lt32_ofNat_false _ _ (by omega) (by omega)
  have hla : lastAck inc.agreed (inc.proto ++ [.received x]) = true →
      ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := fun _ => hofa
  have htw : timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
    simp only [timeWait, hofa, Bool.and_false, Bool.false_and]
  -- SND.UNA after the receive is outstanding and lost
  have hsAfter := TcpLayerTopDataGeneralGoHost.sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have hs1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true := by
    rw [hsAfter.1]; exact hiss
  have hs2 : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [hsAfter.2]; exact env.snd_nxt
  have hol : outstanding (sndState inc.agreed (inc.proto ++ [.received x]))
      (UInt32.ofNat ack.val) = true :=
    TcpLayerTopDataUserHelpers.outstanding_una_true _ _ _ hs1 huna' hs2 hackmax (by omega)
  have hcongTr : congestionNow (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = some pcX := by
    rw [hT2]; simp [congestionNow]
  have hsT : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)), ∀ t', e ≠ .timerExpired t' := by
    intro e he t' h
    subst h
    rcases hTneu _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  have hsR : ∀ e ∈ (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)), ∀ x' m', e = .received x' m' → x'.d.action ≠ .process := by
    intro e he x' m' h
    subst h
    rcases hTneu _ he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
  obtain ⟨hsa, hsl⟩ := adv_entry_sack_lost lwB lwE env hm hiu hgo hact hack hlift hadv hle hsum
    hent hsc hrep hsackArg huna' hsT hsR hprojT hcongTr
    (by show xr.congestion.mss.val = c.congestion.mss.val; rw [xmss])
  -- the ACK covers the recovery point: no loss episode, no post-RTO recovery point
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna']
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv) (by omega),
      Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> omega
  have hepRx := TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_none_after_ack_cover (m := m) env hm
    hft hestL hnew huna' hcov hle
  have hrtoRx := TcpLayerTopDataGeneralGoAdvCongCc.rtoRecoveryPoint_none_after_ack_cover (m := m)
    env hm hft hestL hnew huna' hcov hle
  have hepTr : lossEpisode inc.agreed (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) =
      lossEpisode inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rw [hT1, lossEpisode_append_neutral _ _ _ hTneu]
  have hrtoTr : rtoRecoveryPoint inc.agreed (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = none := by
    rw [hT1, rtoRecoveryPoint_append_neutral _ _ _ hTneu]; exact hrtoRx
  -- an advancing ACK is no fast retransmit
  have hne : (UInt32.ofNat ack.val == UInt32.ofNat c.send.una.val) = false := by
    have h1 := TcpLayerTopDataGeneralGoAdvCongCc.ofNat32_beq _ _ (Nat.le_of_lt hadv)
      (show ack.val - c.send.una.val < 4294967296 by omega)
    rw [decide_eq_false (show ¬ c.send.una.val = ack.val by omega)] at h1
    have hneq : UInt32.ofNat c.send.una.val ≠ UInt32.ofNat ack.val := fun h => by
      rw [h, beq_self_eq_true] at h1; cases h1
    exact beq_eq_false_iff_ne.mpr (Ne.symm hneq)
  have hfrRx : fastRetransmitLoss inc.agreed (entries inc.log ++ [Entry.received x m]) t
      (UInt32.ofNat ack.val) = false := by
    have trigger : lastTrigger (entries inc.log ++ [Entry.received x m]) =
        some ((entries inc.log).length, .received x m) := by
      simpa using lastTrigger_of_getLast
        (List.getLast?_concat (l := entries inc.log) (a := Entry.received x m)) rfl
    unfold fastRetransmitLoss
    rw [trigger]
    dsimp only
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
      show proj (entries inc.log) = inc.proto from rfl, env.snd_una, hne, Bool.and_false]
  have hfrTr : fastRetransmitLoss inc.agreed (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) t (UInt32.ofNat ack.val) = false := by
    rw [hT1, fastRetransmitLoss_append_reactions _ _ _ _ _ (fun e he => by
      rcases hTneu e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> rfl)]
    exact hfrRx
  -- the controller and the flight the threshold reads
  have hcub : cubicOn (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) = TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm := by
    rw [hT2]
    have h1 : cubicOn ((entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) ++
        [Entry.congestion t pcX]) =
        cubicOn (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) := by
      dsimp only [cubicOn, Settings.read]
      rw [lastCall_append_noUser]
      intro e he t' c0 h
      subst h
      rw [List.mem_singleton] at he
      cases he
    rw [h1, TcpLayerTopDataGeneralGoAdvCongCc.cubicOn_head, hm.settings_sync.2.1]
    cases c.settings.algorithm <;> rfl
  have hflightLog : flightSize inc.agreed (inc.proto ++ [.received x]) =
      c.send.max.val - ack.val := by
    unfold flightSize
    simp only [hs1, ite_true, hs2, huna']
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat hle (by omega)
  have hthr : c2.congestion.ssthresh.val ≤
      lossThresholdFor (cubicOn (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))) (flightSize inc.agreed (proj (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))))
        c2.congestion.mss.val := by
    have h := Nat.le_trans s8 (lossThresholdFor_sub_le _ _ _ _)
    rw [xalg, xmax, xuna] at h
    rw [hcub, hproj, hflightLog, s6]
    exact h
  -- the previous loss window, read at the row the entry ran on
  have hprevX : rowPreviousLoss xr (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))) := by
    obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hm.cong_sync hft hestL
    by_cases hF : c.congestion.recovery = .Fast
    · have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
        rcases o6.mp hF with h | h
        · exact o7 h
        · exact h
      obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
      obtain ⟨e1, e2, e3, -⟩ := o8 ep hep
      obtain ⟨hps2, hpe2⟩ := hFast hF
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss_finish (m := m) hep e1 e2 (hsaved hF)
        e3 (by rw [xuna]; omega) hnew env.snd_nxt (by rw [xuna]; exact hle)
        (by rw [xuna]; exact huna') hfl (by rw [← xps, hps2, xuna])
        (by rw [← xpe, hpe2, xuna]) hTneu (by rw [procInc_entries]; simp) rfl
    · have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
        | none => rfl
        | some ep => exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hF
      obtain ⟨hps2, hpe2⟩ := hOpen hF
      exact TcpLayerTopDataGeneralGoAdvCongCc.adv_prev_loss (m := m) o12.1 hep hnew env.snd_nxt
        (by rw [xuna]; exact hadv) (by rw [xuna]; exact hle) (by rw [xuna]; exact huna')
        (by omega) (by rw [← xps, hps2]) (by rw [← xpe, hpe2, xuna]) hTneu
        (by rw [procInc_entries]; simp) rfl
  -- the reaction
  refine TcpLayerTopDataProcBurst.loss_detected_burst_ok (optCong := some _)
    (emitCwndRed := reduced) htr hnp htime'
    (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait) (by rw [hproj]; exact habort)
    (by rw [hproj]; exact hla) (by rw [hproj]; exact htw)
    ⟨by rw [hproj]; exact hol, Or.inl ⟨by rw [hproj]; exact hsa, Or.inr hsl⟩,
      fun _ => hrtoTr⟩ ?_ (fun _ => ⟨_, rfl, hthr⟩) ?_
  · intro v hv
    cases hv
    refine ⟨⟨pcX, hcongTr, ?_⟩, ?_, fun pc' hpc' => Or.inl ?_⟩
    · simp only [hfrTr, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hthr, Or.inr ?_⟩
      show c2.congestion.cwnd.val ≤ c2.congestion.ssthresh.val + 3 * c2.congestion.mss.val
      omega
    · show c2.congestion.mss.val ≤ _
      rw [TcpLayerTopDataGeneralGo.smssCap_snoc_lossDetected, hT2, smssCap_snoc_congestion,
        show entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg =
          (entries inc.log ++ [Entry.received x m]) ++ headEs t optRtt optUrg by simp,
        TcpLayerTopDataGeneralGoReactInputs.smssCap_append_headEs, hmss2]
      exact hsmssCap
    · have hcnLoss : congestionNow ((entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) ++ [Entry.lossDetected t (UInt32.ofNat ack.val)]) =
          congestionNow (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg))) := by
        unfold congestionNow; simp
      rw [hcnLoss, hcongTr] at hpc'
      obtain rfl := Option.some.inj hpc'
      show c2.congestion.mss.val ≤ xr.congestion.mss.val
      rw [s6]
  · dsimp only
    intro hp
    rcases hp with ⟨hactive, -⟩ | ⟨_, w, hw, hstart, _⟩
    · rw [hepTr, hepRx] at hactive; cases hactive
    have hcap : TcpLayerTopCloseArriveUnaSpec.PrevLossCap xr = true := by
      have hp := hprevX
      unfold rowPreviousLoss at hp
      simp only [procInc_entries,
        show (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++ [Entry.congestion t pcX] : List (Entry Msg)))).agreed = inc.agreed from rfl] at hp
      rw [hw] at hp
      obtain ⟨hnonzero, hstartEq, _, _, hlt0, _, hspan, -⟩ := hp
      have hlt := hlt0 (by rw [hepTr]; exact hepRx)
      have hle0 : xr.send_cold.prev_loss_start.val ≤ xr.send.una.val := by
        by_contra h
        have hfalse := TcpLayerTopDataProcPos.le32_ofNat_false (Nat.lt_of_not_ge h)
          (Nat.le_of_lt hspan)
        rw [hstartEq, xuna, hstart] at hfalse
        cases hfalse
      simp [TcpLayerTopCloseArriveUnaSpec.PrevLossCap, hnonzero, hle0, hlt]
    obtain ⟨cs, cw⟩ := s10 hcap
    refine ⟨_, pcX, rfl, hcongTr, ?_, ?_, ?_, hthr⟩
    · show c2.congestion.cwnd.val < xr.congestion.cwnd.val ∨
        xr.congestion.cwnd.val ≤ c2.congestion.mss.val
      rw [s6]
      cases halg : xr.settings.algorithm <;> rw [halg] at cw <;> dsimp only at cw
      · by_cases hsmall : xr.congestion.cwnd.val ≤ xr.congestion.mss.val
        · exact Or.inr hsmall
        · left; omega
      · by_cases hsmall : xr.congestion.cwnd.val ≤ xr.congestion.mss.val
        · exact Or.inr hsmall
        · left
          simp only [show xr.congestion.cwnd.val > xr.congestion.mss.val by omega,
            ↓reduceIte] at cw
          omega
    · show c2.congestion.ssthresh.val < xr.congestion.ssthresh.val ∨
        xr.congestion.ssthresh.val ≤ 2 * c2.congestion.mss.val
      rw [s6]; omega
    · show c2.congestion.cwnd.val ≤ (if cubicOn _ then c2.congestion.ssthresh.val
        else max (xr.congestion.cwnd.val / 2) c2.congestion.mss.val)
      rw [hcub, ← xalg, s6]
      cases halg : xr.settings.algorithm
      · rw [halg] at cw; simpa [TcpLayerTopCloseArriveUnaSpec.isCubic] using cw
      · simpa [TcpLayerTopCloseArriveUnaSpec.isCubic] using s9

#print axioms adv_sack_entry_step

end Step

end TcpLayerTopDataGeneralGoAdvSackStep
