import TcpLayerTopFrameReads

/-! # The frame theorem for `RowMatchesInc` (`TcpLayerTopFrame`)

## Each field across a log step

`Fld.log_frame`: a field holds for the same row against the record's log
after a step (`inc.appendOwn sfx`, call log `l'`) when it held before and
the step keeps every group of log observers the field reads
(`Fld.logReads`). Proved once per field.

Two fields need more than their own statement: `retrans_sync` reads the
retransmission observers at SND.UNA only while SND.UNA is outstanding, which
follows from `snd_sync` of the same match and the row's send bounds
(`RowBounds`, a conjunct of `RowsInv.slot_wf` for every row with a four-tuple:
`rowBounds_of_rowsInv`);
`rcv_sync` reads the ACKs sent against RCV.NXT, which its own receive-state
conjunct ties to the row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The send bounds of a live row (`RowsInv.slot_wf`): ISS ≤ SND.UNA ≤ SND.MAX
and at most 2^30 + 2 octets in flight. -/
def RowBounds {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826

/-- A live row in a slot of a host meeting `RowsInv` has its send bounds. -/
theorem rowBounds_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn}
    (hs : SlotSome mem s i row) : HasFourTuple row.state → RowBounds row := by
  intro hft
  obtain ⟨-, h2, h3, h4, -, h6, -⟩ := (hrows.slot_wf i row hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  exact ⟨h2, le_trans h3 h4, h6⟩

/-- SND.UNA is outstanding while SND.UNA < SND.MAX, within the window. -/
theorem outstanding_una_of (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    have hm : (UInt32.ofNat m).toNat = m % 4294967296 := by simp
    have hu : (UInt32.ofNat u).toNat = u % 4294967296 := by simp
    rw [UInt32.toNat_sub, hm, hu]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A field holds for the same row after a log step that keeps every group of
log observers it reads. -/
theorem Fld.log_frame (f : Fld) {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (hk : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx)
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l' nm row (Inc.appendOwn inc sfx) := by
  cases f
  case in_names => exact (hk .names (by decide)) nm h
  case not_ended =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.1 h
  case not_awaiting_rst =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.1 h
  case not_pending_abort =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.2.1 h
  case no_abort_call =>
    have k := hk .live (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k.2.2.2.1 h
  case no_pending_obl =>
    have k := hk .obl (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k h
  case live_sync =>
    have k := hk .live (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.Kept, keptOf] at k kc
    dsimp only [Fld.holds, appendOwn_agreed, appendOwn_start] at h ⊢
    intro hft
    obtain ⟨h1, h2⟩ := h hft
    exact ⟨k.2.2.2.2 h1, fun hss => by rw [kc.2.1]; exact h2 hss⟩
  case path_room =>
    have k := hk .pathRoom (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact k h
  case listen_sync =>
    have k := hk .listenLog (by decide)
    simp only [Obs.Kept, keptOf] at k
    exact fun hst => k (boundToAddr row.bound) (UInt16.ofNat row.ends.local_port.val) (h hst)
  case ts_sync =>
    have kt := hk .ts (by decide)
    have kb := hk .bytesSent (by decide)
    simp only [Obs.Kept, keptOf] at kt kb
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hs
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hs
    refine ⟨fun hss => kt.1 (p1 hss), p2, p3, fun t => by simpa only [kb] using p4 t,
      by simpa only [kb] using p5, fun t ht => by simpa only [kb] using p6 t ht,
      fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, e1, e2, e3, e4⟩ := kt.2 tc' htc'
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
    exact ⟨e1.trans q1, e2.trans q2, e3.trans q3, fun hv => q4 (by rw [← e4]; exact hv), q5, q6⟩
  case cong_sync => exact (hk .congF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case ecn_sync => exact (hk .ecnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case karn_sync => exact (hk .karnF (by decide)) _ _ _ _ _ _ lwB lwE row h
  case rcv_sync =>
    have kr := hk .rcv (by decide)
    have ks := hk .sentAcks (by decide)
    simp only [Obs.Kept, keptOf] at kr ks
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hss
    obtain ⟨rs, hrs, hn, hfd, hfn, hpf, hs1, hs2, hq⟩ := h hft hss
    have hok : SentAcksOk inc.agreed inc.proto row.recv.next.val row.recv.edge.val := by
      unfold SentAcksOk; exact ⟨hs1, hs2⟩
    have hok' := ks.2 row.recv.next.val row.recv.edge.val
      ⟨rs, hrs, hn⟩ hok
    unfold SentAcksOk at hok'
    obtain ⟨t1, t2⟩ := hok'
    exact ⟨rs, by rw [kr.1]; exact hrs, hn, hfd, hfn, by rw [kr.2.1]; exact hpf, t1, t2, hq⟩
  case retrans_sync =>
    have kst := hk .stall (by decide)
    have kp := hk .pfx (by decide)
    have kc := hk .calls (by decide)
    simp only [Obs.Kept, keptOf] at kst kp kc
    have hsnd := hm.snd_sync
    dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
    intro hft hlt
    obtain ⟨hb1, -, hb3⟩ := hb hft
    obtain ⟨si, su, sn, -⟩ := hsnd hft (by omega)
    have hout : outstanding (sndState inc.agreed (proj (entries inc.log)))
        (UInt32.ofNat row.send.una.val) = true :=
      outstanding_una_of _ _ _ (by rw [show proj (entries inc.log) = inc.proto from rfl, si]; rfl)
        su sn hlt hb3
    obtain ⟨e1, e2, e3⟩ := kst.2 _ hout
    obtain ⟨s, hs⟩ := kp
    obtain ⟨r1, r2, r3, r4⟩ := h hft hlt
    refine ⟨by rw [e1]; exact r1, r2, fun hw => by rw [e2]; exact r3 hw, fun hrad hrep => ?_⟩
    rw [kc.2.2.2.2.2.2.2.2.1] at hrep
    obtain ⟨k, t, hsame, hreach, hkt⟩ := r4 hrad hrep
    have hkl : k < (entries inc.log).length := hsame.1
    refine ⟨k, t, e3 k hsame, ?_, ?_⟩
    · rw [hs, List.take_append_of_le_length (Nat.le_of_lt hkl)]; exact hreach
    · rw [hs, List.getElem?_append_left hkl]; exact hkt
  all_goals
    simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, Obs.Kept, keptOf, List.not_mem_nil, IsEmpty.forall_iff, implies_true] at hk
    simpa only [Fld.holds, appendOwn_agreed, appendOwn_start, appendOwn_pair, hk] using h

end

end TcpLayerTopFrame


/-! ## Keeping a group of log observers composes

`Obs.Kept.trans`: a step that keeps group `o` from `l1`, `inc` to `l2`,
`inc.appendOwn s1`, followed by one that keeps it from there to `l3` and
`(inc.appendOwn s1).appendOwn s2`, keeps it from `l1`, `inc` to `l3`,
`inc.appendOwn (s1 ++ s2)`. So the events of a step are taken one at a time:
each event class proves which groups one event keeps, and a step of several
events keeps a group when each of its events does.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- Keeping a group composes over consecutive events. -/
theorem Obs.Kept.trans (o : Obs) {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)} {inc : Inc Msg}
    {s1 s2 : List (Ev Msg)}
    (h1 : o.Kept nm l1 inc l2 s1) (h2 : o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    o.Kept nm l1 inc l3 (s1 ++ s2) := by
  cases o <;>
    simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, appendOwn_appendOwn] at h1 h2 ⊢
  case names => exact fun n hn => h2 n (h1 n hn)
  case live =>
    exact ⟨fun x => h2.1 (h1.1 x), fun x => h2.2.1 (h1.2.1 x), fun x => h2.2.2.1 (h1.2.2.1 x),
      fun x => h2.2.2.2.1 (h1.2.2.2.1 x), fun x => h2.2.2.2.2 (h1.2.2.2.2 x)⟩
  case obl => exact fun x => h2 (h1 x)
  case pathRoom => exact fun x => h2 (h1 x)
  case listenLog => exact fun b port x => h2 b port (h1 b port x)
  case congF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case pfx =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
  case sentAcks =>
    refine ⟨h2.1.trans h1.1, fun n e hn hok => h2.2 n e ?_ (h1.2 n e hn hok)⟩
    obtain ⟨rs, hrs, hnx⟩ := hn
    exact ⟨rs, by rw [h1.1]; exact hrs, hnx⟩
  case ts =>
    refine ⟨fun x => h2.1 (h1.1 x), fun tc2 htc2 => ?_⟩
    obtain ⟨tc1, htc1, a1, a2, a3, a4⟩ := h2.2 tc2 htc2
    obtain ⟨tc, htc, b1, b2, b3, b4⟩ := h1.2 tc1 htc1
    exact ⟨tc, htc, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  case stall =>
    refine ⟨h2.1.trans h1.1, fun y hy => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h1.2 y hy
    obtain ⟨b1, b2, b3⟩ := h2.2 y (by rw [h1.1]; exact hy)
    exact ⟨b1.trans a1, b2.trans a2, fun k hk => b3 k (a3 k hk)⟩
  all_goals first
    | exact h2.trans h1
    | simp only [h2, h1, and_self, implies_true]

/-- Keeping a list of groups composes over consecutive events. -/
theorem Obs.kept_trans_all {kept : List Obs} {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)}
    {inc : Inc Msg} {s1 s2 : List (Ev Msg)}
    (h1 : ∀ o ∈ kept, o.Kept nm l1 inc l2 s1)
    (h2 : ∀ o ∈ kept, o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    ∀ o ∈ kept, o.Kept nm l1 inc l3 (s1 ++ s2) :=
  fun o ho => Obs.Kept.trans o (h1 o ho) (h2 o ho)

end TcpLayerTopFrame


/-! ## The frame theorem

A step takes a row `row` matched against its record's last log `inc` and the
call log `l` to a row `row'`, the log `inc.appendOwn sfx` (its own events
with `sfx` appended) and a call log `l'`. It states:

* `changed`: the row parts it may change; every other part is kept
  (`Part.Same`: equal, or for `now` grown);
* `kept`: the groups of log observers its events keep (`Obs.Kept`).

`rowMatchesInc_frame` then gives the new match from the old one, the row's
send bounds, and a proof of only the touched fields: those that read a
changed part or a group not in `kept` (`Fld.Touched`). Every other field is
carried by `Fld.row_frame` and `Fld.log_frame`, each proved once per field.

Use: `refine rowMatchesInc_frame hm hb [parts] hparts [groups] hgroups ?_`,
then `frame_rest`, which leaves one goal per touched field, named by the
field (`case owed_sync => ...`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

/-- Field `f` reads a part in `changed` or a group of log observers not in `kept`. -/
def Fld.Touched (f : Fld) (changed : List Part) (kept : List Obs) : Bool :=
  f.rowReads.any (fun p => decide (p ∈ changed)) || f.logReads.any (fun o => decide (o ∉ kept))

theorem Fld.untouched_row {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ p ∈ f.rowReads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.1 p hp hc

theorem Fld.untouched_log {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ o ∈ f.logReads, o ∈ kept := by
  intro o ho
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact Classical.byContradiction fun hn => h.2 o ho hn

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The frame theorem: a step that changes only the row parts in `changed`
and keeps the groups of log observers in `kept` keeps every field of the
match that reads neither; the step proves the touched fields. -/
theorem rowMatchesInc_frame {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : HasFourTuple row.state → RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.Touched changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.Touched changed kept with
  | true => exact hrest f ht
  | false =>
    have hlog' : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log ht o ho)
    have hrow' : RowAgree f.rowReads row row' :=
      fun p hp => hrow p (Fld.untouched_row ht p hp)
    exact f.row_frame hrow' (f.log_frame hm hb hlog' (rowMatchesInc_field hm f))

/-- The row-only frame: a step that changes only the parts in `changed` and
leaves the logs as they were keeps every field that reads no changed part. -/
theorem rowMatchesInc_row_step {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hrest : ∀ f : Fld, f.rowReads.any (fun p => decide (p ∈ changed)) = true →
      f.holds lwB lwE l nm row' inc) :
    RowMatchesInc lwB lwE l nm row' inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.rowReads.any (fun p => decide (p ∈ changed)) with
  | true => exact hrest f ht
  | false =>
    have hrow' : RowAgree f.rowReads row row' := fun p hp => hrow p (by
      intro hc
      simp only [List.any_eq_false, decide_eq_true_eq] at ht
      exact ht p hp hc)
    exact f.row_frame hrow' (rowMatchesInc_field hm f)

end

/-- After `refine rowMatchesInc_frame ... ?_` (or `rowMatchesInc_row_step`):
one goal per touched field, the untouched ones closed by evaluation. -/
macro "frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf))

end TcpLayerTopFrame
