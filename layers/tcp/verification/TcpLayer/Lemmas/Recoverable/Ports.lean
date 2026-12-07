import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Extend

/-! # TcpLayerTopRecoverable: HostReads of entries, ports and local address -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section ExtendHelpers
variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- Every `.sent` and `.received` entry in `entries c.log` of any incarnation
`c ∈ cs nm` in a `HostReads` has its ports and `localAddress` matching `c.pair`. -/
theorem hostReads_entries_ports_localAddr
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm,
      (∀ x m, Entry.sent x m ∈ entries c.log →
        x.seg.header.srcPort = c.pair.localSocket.port ∧
        x.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ x m, Entry.received x m ∈ entries c.log →
        x.seg.header.dstPort = c.pair.localSocket.port ∧
        x.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) := by
  have hRec := hR.1 nm hnm
  obtain ⟨⟨c0, r0, hcs, hfresh0, hcar0⟩, hL, hP, hRe, -, hfl, -, htag, hOkAll⟩ := hRec
  -- Helper: map index `k` in `subLog nm L` back to its index `i` in `L` with
  -- `(subLog nm (L.take i)).length = k` and `L[i]? = some (.conn nm x)`.
  have hsub_to_L : ∀ (K : List (HostEv Message)) (k : Nat) (x : Tagged Message),
      (subLog nm K)[k]? = some x →
      ∃ i < K.length, K[i]? = some (HostEv.conn nm x) ∧ (subLog nm (K.take i)).length = k := by
    intro K
    induction K with
    | nil => intro _ _ h; simp [subLog] at h
    | cons e rest ih =>
      intro k x hk
      cases e with
      | conn m y =>
        by_cases hm : m = nm
        · subst hm
          simp only [subLog, ↓reduceIte] at hk
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            subst hk
            exact ⟨0, Nat.succ_pos _, rfl, rfl⟩
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hk
            obtain ⟨i, hilt, hi, hlen⟩ := ih k' x hk
            refine ⟨i + 1, Nat.succ_lt_succ hilt, hi, ?_⟩
            simp [subLog, hlen]
        · simp only [subLog, hm, ↓reduceIte] at hk
          obtain ⟨i, hilt, hi, hlen⟩ := ih k x hk
          refine ⟨i + 1, Nat.succ_lt_succ hilt, hi, ?_⟩
          simp [subLog, hm, hlen]
      | _ =>
        simp only [subLog] at hk
        obtain ⟨i, hilt, hi, hlen⟩ := ih k x hk
        refine ⟨i + 1, Nat.succ_lt_succ hilt, hi, ?_⟩
        simp [subLog, hlen]
  have ownAt : ∀ (before : List (Inc Message)) (a : Inc Message) (after : List (Inc Message)),
      cs nm = before ++ a :: after →
      ∀ j e, a.own[j]? = some e →
      ∃ i x, L[i]? = some (.conn nm x) ∧ x.ev = e ∧ TagOk a.pair x ∧
        current (cs nm) (subLog nm (L.take i)).length = some (a, a.carried ++ a.own.take j) := by
    intro pre_xs a post_xs hsp j e hj
    have hjlt := (List.getElem?_eq_some_iff.mp hj).1
    let k := total pre_xs + j
    have hflat_k : ((cs nm).map fun d => d.own).flatten[k]? = some e := by
      rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
      have hlen_pre : ((pre_xs.map fun d => d.own).flatten).length = total pre_xs := rfl
      rw [List.getElem?_append_right (by omega), hlen_pre, Nat.add_sub_cancel_left,
        List.getElem?_append_left hjlt]
      exact hj
    rw [← hfl] at hflat_k
    rcases htk : (subLog nm L)[k]? with _ | x
    · rw [List.getElem?_map, htk] at hflat_k; cases hflat_k
    · rw [List.getElem?_map, htk] at hflat_k
      simp only [Option.map_some, Option.some.injEq] at hflat_k
      obtain ⟨d, hd_at, hxt⟩ := htag k x htk
      have hat_a : incAt (cs nm) k = some a := by
        rw [hsp, incAt_append]
        have hnot : ¬ k < total pre_xs := by omega
        simp only [hnot, ↓reduceIte, k, Nat.add_sub_cancel_left, incAt, hjlt]
      rw [hat_a] at hd_at; cases hd_at
      obtain ⟨i, _, hiL, hlen_i⟩ := hsub_to_L L k x htk
      have hcur : current (cs nm) (subLog nm (L.take i)).length = some (a, a.carried ++ a.own.take j) := by
        rw [hlen_i, hsp]
        have hgo_c : ∀ (ps : List (Inc Message)) (n : Nat),
            current (ps ++ a :: post_xs) (total ps + n) = current (a :: post_xs) n := by
          intro ps n
          induction ps with
          | nil => simp [total]
          | cons u v ihv =>
            rw [List.cons_append, total_cons, current_cons_ne (by simp)]
            have hnot : ¬ u.own.length + total v + n < u.own.length := by omega
            simp only [hnot, ↓reduceIte, show u.own.length + total v + n - u.own.length = total v + n by omega]
            exact ihv
        rw [hgo_c pre_xs j]
        cases post_xs with
        | nil => rfl
        | cons _ _ => simp [current, hjlt]
      exact ⟨i, x, hiL, hflat_k, hxt, hcur⟩
  -- Helper: any `.entry (.received r m)` in `a.own` with `a ∈ cs nm` cannot have
  -- `phase a.agreed (proj (entries (a.carried ++ a.own.take j))) = .start`, `activeOpen = false`,
  -- AND `r.d.action ≠ .process`!
  have hown_rx_start_proc : ∀ (pre_xs : List (Inc Message)) (a : Inc Message) (post_xs : List (Inc Message)),
      cs nm = pre_xs ++ a :: post_xs →
      ∀ j r m, a.own[j]? = some (.entry (.received r m)) →
        phase a.agreed (proj (entries (a.carried ++ a.own.take j))) = .start →
        activeOpen (a.carried ++ a.own.take j) = false →
        r.d.action = .process := by
    intro pre_xs a post_xs hsp j r m hj hph hnao
    obtain ⟨i, x, hiL, hev, hxt, hcur⟩ :=
      ownAt pre_xs a post_xs hsp j (.entry (.received r m)) hj
    have hpair : x.pair = some a.pair := hxt.2.1 (by simp [hev, Ev.addressed])
    have hevok := hR.2.1 i _ hiL
    simp only [EvOk, hev, hpair] at hevok
    obtain ⟨w, -, hholds, hlist⟩ := hevok
    cases w with
    | tcb p =>
      simp only [Holds, recordAt, stateOf, hcur] at hholds
      split at hholds
      · cases hholds
      · simp only [hph, beq_self_eq_true, ↓reduceIte] at hholds
        by_cases hl : listens (a.carried ++ List.take j a.own) = true
        · simp only [hl, ↓reduceIte] at hholds
          cases haw : awaitsAt nm (L.take i) <;> simp [haw] at hholds
        · simp [hl, hnao] at hholds
    | listen l => exact (hlist l rfl).1
    | closed _ => cases hholds
    | ignored => cases hholds
  have passiveHardAt : ∀ (before : List (Inc Message)) (a : Inc Message) (after : List (Inc Message)),
      cs nm = before ++ a :: after →
      ended (proj (entries a.carried)) = false →
      ∀ t, Event.closed t (.hardIcmp true) ∈ a.proto →
      ∃ k, a.log[k]? = some (.entry (.wire (.closed t (.hardIcmp true)))) ∧
        openedPassively (entries (a.log.take k)) = true := by
    intro before a after ordered carried t hard
    let finish := Event.closed t (.hardIcmp true)
    have atEntry : Entry.wire finish ∈ entries a.log := by
      obtain ⟨ev, mem, witness⟩ := List.mem_filterMap.mp hard
      cases ev with
      | wire w =>
        have eq : w = finish := Option.some.inj witness
        subst w
        exact mem
      | user _ c => cases c <;> cases witness
      | _ => cases witness
    have fromEntries : ∀ es : List (Ev Message),
        Entry.wire finish ∈ entries es → Ev.entry (.wire finish) ∈ es := by
      intro es
      induction es with
      | nil => intro impossible; cases impossible
      | cons ev tail ih =>
        cases ev <;> simp [entries]
        · intro he
          rcases he with he | he
          · exact Or.inl he
          · exact Or.inr (ih he)
        · exact ih
        · exact ih
    have owned : Ev.entry (Entry.wire finish) ∈ a.own := by
      have recorded := fromEntries _ atEntry
      unfold Conn.log at recorded
      rcases List.mem_append.mp recorded with fromCarried | fromOwn
      · have inEntries : Entry.wire finish ∈ entries a.carried :=
          entries_mem_mono (left := [Ev.entry (.wire finish)]) (fun e he => by
            simp only [List.mem_singleton] at he
            subst e
            exact fromCarried) (by simp [entries])
        have inProj : finish ∈ proj (entries a.carried) := List.mem_filterMap.mpr ⟨_, inEntries, rfl⟩
        obtain ⟨pre, post, equation⟩ := List.append_of_mem inProj
        rw [equation, show finish :: post = [finish] ++ post from rfl, ← List.append_assoc] at carried
        have endedBefore := ended_prefix_false _ _ carried
        rw [Uniq.ended_snoc] at endedBefore
        simp [finish] at endedBefore
      · exact fromOwn
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp owned
    obtain ⟨i, x, hi, shape, _, hcur⟩ := ownAt before a after ordered j _ hj
    have evidence := hR.2.1 i _ hi
    simp only [EvOk, shape, finish] at evidence
    obtain ⟨_, _, c, evs, _, _, read, _, _, _, _, _, passive, _⟩ := evidence
    rw [hcur] at read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    let k := a.carried.length + j
    have atClose : a.log[k]? = some (.entry (.wire finish)) := by
      unfold Conn.log
      rw [List.getElem?_append_right (by dsimp [k]; omega), Nat.add_sub_cancel_left]
      exact hj
    have beforeClose : a.log.take k = a.carried ++ a.own.take j := by
      unfold Conn.log
      rw [List.take_append, List.take_of_length_le (by dsimp [k]; omega), Nat.add_sub_cancel_left]
    exact ⟨k, atClose, beforeClose.symm ▸ ((Bool.and_eq_true _ _).mp passive).1⟩
  -- First, for every `c ∈ cs nm`, every `ev ∈ c.own` satisfies `TagOk c.pair` (in particular `Ev.ends`).
  have hown_ends : ∀ c ∈ cs nm, ∀ ev ∈ c.own,
      ∀ lp rp la, ev.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address := by
    intro c hc ev hev lp rp la hends
    have hidx : ∀ (ys : List (Inc Message)), c ∈ ys → ev ∈ c.own →
        ∃ k, ((ys.map fun d => d.own).flatten)[k]? = some ev ∧ incAt ys k = some c := by
      intro ys
      induction ys with
      | nil => intro h; cases h
      | cons a rest ih =>
        intro hmem hev'
        rcases List.mem_cons.mp hmem with rfl | hr
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hev'
          have hjlt := (List.getElem?_eq_some_iff.mp hj).1
          refine ⟨j, ?_, by simp [incAt, hjlt]⟩
          simp only [List.map_cons, List.flatten_cons]
          rw [List.getElem?_append_left hjlt]; exact hj
        · obtain ⟨k, hk, hat⟩ := ih hr hev'
          refine ⟨a.own.length + k, ?_, ?_⟩
          · simp only [List.map_cons, List.flatten_cons]
            rw [List.getElem?_append_right (Nat.le_add_right _ _)]
            simpa using hk
          · simp only [incAt]
            have hnot : ¬ a.own.length + k < a.own.length := by omega
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
            exact hat
    obtain ⟨k, hk_flat, hat⟩ := hidx (cs nm) hc hev
    rw [← hfl] at hk_flat
    rcases htk : (subLog nm L)[k]? with _ | x
    · rw [List.getElem?_map, htk] at hk_flat; cases hk_flat
    · rw [List.getElem?_map, htk] at hk_flat
      simp only [Option.map_some, Option.some.injEq] at hk_flat
      obtain ⟨d, hd_at, hxt⟩ := htag k x htk
      rw [hat] at hd_at; cases hd_at
      rw [← hk_flat] at hends
      exact hxt.2.2.1 lp rp la hends
  have hown_ok : ∀ c ∈ cs nm,
      (∀ x m, Entry.sent x m ∈ entries c.own →
        x.seg.header.srcPort = c.pair.localSocket.port ∧
        x.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ x m, Entry.received x m ∈ entries c.own →
        x.seg.header.dstPort = c.pair.localSocket.port ∧
        x.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) := by
    intro c hc
    have hmem_ev : ∀ (es : List (Ev Message)) (ent : Entry Message),
        ent ∈ entries es →
        (∀ x m, ent = .sent x m → Ev.entry ent ∈ es) ∧
        (∀ x m, ent = .received x m → Ev.entry ent ∈ es) := by
      intro es ent
      induction es with
      | nil => intro h; cases h
      | cons a r ih =>
        intro h
        cases a with
        | entry e0 =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨fun _ _ _ => List.mem_cons_self, fun _ _ _ => List.mem_cons_self⟩
          · exact ⟨fun x m hm => List.mem_cons_of_mem _ ((ih hr).1 x m hm),
              fun x m hm => List.mem_cons_of_mem _ ((ih hr).2 x m hm)⟩
        | dropped _ _ _ =>
          exact ⟨fun x m hm => List.mem_cons_of_mem _ ((ih h).1 x m hm),
            fun x m hm => List.mem_cons_of_mem _ ((ih h).2 x m hm)⟩
        | reset _ _ _ =>
          simp only [entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨fun _ _ h0 => (by cases h0), fun _ _ h0 => (by cases h0)⟩
          · exact ⟨fun x m hm => List.mem_cons_of_mem _ ((ih hr).1 x m hm),
              fun x m hm => List.mem_cons_of_mem _ ((ih hr).2 x m hm)⟩
    refine ⟨fun x m hm => ?_, fun x m hm => ?_⟩
    · have hev := (hmem_ev c.own (.sent x m) hm).1 x m rfl
      exact hown_ends c hc _ hev _ _ _ rfl
    · have hev := (hmem_ev c.own (.received x m) hm).2 x m rfl
      exact hown_ends c hc _ hev _ _ _ rfl
  -- Induct along `cs nm`, maintaining matching ports/localAddress AND that any `phase = .start`
  -- prefix of `c.log` contains zero `.sent` and zero `.received` entries!
  have hgo : ∀ (b? : Option (Inc Message)) (pre_xs ys : List (Inc Message)),
      cs nm = pre_xs ++ ys →
      (∀ b, b? = some b →
        (∀ x m, Entry.sent x m ∈ entries b.log →
          x.seg.header.srcPort = b.pair.localSocket.port ∧
          x.seg.header.dstPort = b.pair.remoteSocket.port ∧
          m.localAddress = b.pair.localSocket.address) ∧
        (∀ x m, Entry.received x m ∈ entries b.log →
          x.seg.header.dstPort = b.pair.localSocket.port ∧
          x.seg.header.srcPort = b.pair.remoteSocket.port ∧
          m.localAddress = b.pair.localSocket.address) ∧
        (∀ k, phase b.agreed (proj (entries (b.log.take k))) = .start →
          activeOpen (b.log.take k) = false →
          ended (proj (entries (b.log.take k))) = false →
          (∀ x m, Entry.sent x m ∉ entries (b.log.take k)) ∧
          (∀ x m, Entry.received x m ∉ entries (b.log.take k))) ∧
        (∀ a r, ys = a :: r → a.start = .reopened →
          a.pair = b.pair ∧
          (peerSyn (proj (entries b.log.dropLast))).isSome = true ∧
          (ourFinSeq (proj (entries b.log.dropLast))).isSome = true ∧
          ended (proj (entries b.log.dropLast)) = false)) →
      Linked (b?.map Inc.toConn) (ys.map Inc.toConn) →
      PairsLinked ys →
      IncReopens cfgOf secret tolPpm ys →
      (∀ a r, ys = a :: r →
        (∀ x m, Entry.sent x m ∈ entries a.carried →
          x.seg.header.srcPort = a.pair.localSocket.port ∧
          x.seg.header.dstPort = a.pair.remoteSocket.port ∧
          m.localAddress = a.pair.localSocket.address) ∧
        (∀ x m, Entry.received x m ∈ entries a.carried →
          x.seg.header.dstPort = a.pair.localSocket.port ∧
          x.seg.header.srcPort = a.pair.remoteSocket.port ∧
          m.localAddress = a.pair.localSocket.address) ∧
        (∀ k, phase a.agreed (proj (entries (a.carried.take k))) = .start →
          activeOpen (a.carried.take k) = false →
          ended (proj (entries (a.carried.take k))) = false →
          (∀ x m, Entry.sent x m ∉ entries (a.carried.take k)) ∧
          (∀ x m, Entry.received x m ∉ entries (a.carried.take k))) ∧
        ended (proj (entries a.carried)) = false ∧
        (a.start.isResumed = true →
          (peerSyn (proj (entries a.carried))).isSome = true ∧
          (ourFinSeq (proj (entries a.carried))).isSome = true)) →
      ∀ c ∈ ys,
        (∀ x m, Entry.sent x m ∈ entries c.log →
          x.seg.header.srcPort = c.pair.localSocket.port ∧
          x.seg.header.dstPort = c.pair.remoteSocket.port ∧
          m.localAddress = c.pair.localSocket.address) ∧
        (∀ x m, Entry.received x m ∈ entries c.log →
          x.seg.header.dstPort = c.pair.localSocket.port ∧
          x.seg.header.srcPort = c.pair.remoteSocket.port ∧
          m.localAddress = c.pair.localSocket.address) := by
    intro b? pre_xs ys
    induction ys generalizing b? pre_xs with
    | nil => intro _ _ _ _ _ _ _ hc; cases hc
    | cons a rest ih =>
      intro hsp hb hLy hPy hRey hcar_a
      have ha_mem : a ∈ cs nm := by rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
      have ⟨ha_car1, ha_car2, ha_car_start, ha_car_ended, _⟩ := hcar_a a rest rfl
      have ha_own := hown_ok a ha_mem
      have ha_log :
          (∀ x m, Entry.sent x m ∈ entries a.log →
            x.seg.header.srcPort = a.pair.localSocket.port ∧
            x.seg.header.dstPort = a.pair.remoteSocket.port ∧
            m.localAddress = a.pair.localSocket.address) ∧
          (∀ x m, Entry.received x m ∈ entries a.log →
            x.seg.header.dstPort = a.pair.localSocket.port ∧
            x.seg.header.srcPort = a.pair.remoteSocket.port ∧
            m.localAddress = a.pair.localSocket.address) := by
        refine ⟨fun x m hm => ?_, fun x m hm => ?_⟩
        · unfold Conn.log at hm
          rw [entries_append, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact ha_car1 x m h1
          · exact ha_own.1 x m h2
        · unfold Conn.log at hm
          rw [entries_append, List.mem_append] at hm
          rcases hm with h1 | h2
          · exact ha_car2 x m h1
          · exact ha_own.2 x m h2
      have ha_log_start : ∀ k, phase a.agreed (proj (entries (a.log.take k))) = .start →
          activeOpen (a.log.take k) = false →
          ended (proj (entries (a.log.take k))) = false →
          (∀ x m, Entry.sent x m ∉ entries (a.log.take k)) ∧
          (∀ x m, Entry.received x m ∉ entries (a.log.take k)) := by
        intro k hk_phase hnao_k hne_k
        by_cases hle : k ≤ a.carried.length
        · have htk : a.log.take k = a.carried.take k := List.take_append_of_le_length hle
          rw [htk] at hk_phase hnao_k hne_k ⊢
          exact ha_car_start k hk_phase hnao_k hne_k
        · -- `k > a.carried.length`, so `a.log.take k = a.carried ++ a.own.take (k - a.carried.length)`.
          obtain ⟨net_a, -, -, htr_a⟩ := hOkAll a ha_mem
          have hv_a : ValidTraceUntimed cfgOf secret net_a tolPpm a.agreed a.proto := htr_a.2.2.2.2.1
          have hUserState_a : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
            htr_a.user_calls_state
          have hended_pre : ∀ m, m ≤ k → ended (proj (entries (a.log.take m))) = false := by
            intro m hm
            have hsp_m : a.log.take k = a.log.take m ++ (a.log.take k).drop m := by
              conv_lhs => rw [← List.take_append_drop m (a.log.take k)]
              rw [List.take_take, Nat.min_eq_left hm]
            rw [hsp_m, entries_append, proj, List.filterMap_append] at hne_k
            exact ended_prefix_false _ _ hne_k
          have hnao_pre : ∀ m, m ≤ k → activeOpen (a.log.take m) = false :=
            fun m hm => activeOpen_prefix_false hUserState_a hnao_k hne_k hm
          set sp := proj (entries (a.log.take k))
          have hps_none : peerSyn sp = none := by
            unfold phase at hk_phase
            cases hps : (peerSyn sp).isSome with
            | false => exact Option.isNone_iff_eq_none.mp (by simpa using hps)
            | true => rw [hps] at hk_phase; split at hk_phase <;> simp at hk_phase
          have hos_nil : ourSyns sp = [] := by
            unfold phase at hk_phase
            have hps : (peerSyn sp).isSome = false := by rw [hps_none]; rfl
            simp only [hps, established, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hk_phase
            cases ho : (ourSyns sp).isEmpty with
            | true => exact List.isEmpty_iff.mp ho
            | false => rw [ho] at hk_phase; simp at hk_phase
          have hsp_pre_start : ∀ m, m ≤ sp.length → phase a.agreed (sp.take m) = .start := by
            intro m hm
            have hps_m : peerSyn (sp.take m) = none := by
              cases h1 : peerSyn (sp.take m) with
              | none => rfl
              | some r =>
                have hs : (peerSyn (sp.take m)).isSome = true := by rw [h1]; rfl
                have hmo := Uniq.peerSyn_isSome_mono (sp.take m) (sp.drop m) hs
                rw [List.take_append_drop, hps_none] at hmo; simp at hmo
            have hos_m : ourSyns (sp.take m) = [] := by
              have h1 : ourSyns sp = ourSyns (sp.take m) ++ ourSyns (sp.drop m) := by
                conv_lhs => rw [← List.take_append_drop m sp, Uniq.ourSyns_append]
              rw [hos_nil] at h1
              exact (List.append_eq_nil_iff.mp h1.symm).1
            simp [phase, established, hps_m, hos_m]
          have htk_eq : a.log.take k = a.carried ++ a.own.take (k - a.carried.length) := by
            unfold Conn.log
            rw [List.take_append]
            have h1 : a.carried.take k = a.carried := List.take_of_length_le (by omega)
            rw [h1]
          have hcar_ph : phase a.agreed (proj (entries a.carried)) = .start := by
            have h1 : sp = proj (entries a.carried) ++ proj (entries (a.own.take (k - a.carried.length))) := by
              dsimp only [sp]; rw [htk_eq, entries_append]; simp [proj, List.filterMap_append]
            have h2 := hsp_pre_start (proj (entries a.carried)).length (by rw [h1]; simp)
            rwa [h1, List.take_left] at h2
          have htk_car : a.log.take a.carried.length = a.carried := by
            unfold Conn.log; rw [List.take_left]
          have hcar_none := ha_car_start a.carried.length (by rwa [List.take_length])
            (by rw [List.take_length, ← htk_car]; exact hnao_pre a.carried.length (by omega))
            (by rw [List.take_length, ← htk_car]; exact hended_pre a.carried.length (by omega))
          rw [List.take_length] at hcar_none
          have hown_no_rx : ∀ x m, Entry.received x m ∉ entries (a.own.take (k - a.carried.length)) := by
            intro x m hmem
            -- Find index `j < k - a.carried.length` with `a.own[j]? = some (.entry (.received x m))`!
            have hex : ∃ j < (a.own.take (k - a.carried.length)).length,
                (a.own.take (k - a.carried.length))[j]? = some (.entry (.received x m)) := by
              have hgo_f : ∀ (es : List (Ev Message)), Entry.received x m ∈ entries es →
                  ∃ j < es.length, es[j]? = some (.entry (.received x m)) := by
                intro es
                induction es with
                | nil => intro h; cases h
                | cons u v ihv =>
                  intro h
                  cases u with
                  | entry e0 =>
                    simp only [entries, List.mem_cons] at h
                    rcases h with rfl | hr
                    · exact ⟨0, Nat.succ_pos _, rfl⟩
                    · obtain ⟨j, hjlt, hj⟩ := ihv hr
                      exact ⟨j + 1, Nat.succ_lt_succ hjlt, hj⟩
                  | dropped _ _ _ =>
                    obtain ⟨j, hjlt, hj⟩ := ihv h
                    exact ⟨j + 1, Nat.succ_lt_succ hjlt, hj⟩
                  | reset _ _ _ =>
                    simp only [entries, List.mem_cons] at h
                    rcases h with h0 | hr
                    · cases h0
                    · obtain ⟨j, hjlt, hj⟩ := ihv hr
                      exact ⟨j + 1, Nat.succ_lt_succ hjlt, hj⟩
              exact hgo_f _ hmem
            obtain ⟨j, hjlt, hj⟩ := hex
            have hjlt_k : j < k - a.carried.length := by
              have := (List.length_take).symm ▸ hjlt; omega
            rw [List.getElem?_take_of_lt hjlt_k] at hj
            have hph_j : phase a.agreed (proj (entries (a.carried ++ a.own.take j))) = .start := by
              have hsub_tk : a.own.take (k - a.carried.length) =
                  a.own.take j ++ (a.own.take (k - a.carried.length)).drop j := by
                conv_lhs => rw [← List.take_append_drop j (a.own.take (k - a.carried.length))]
                rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt_k)]
              have hsp_j : sp = proj (entries (a.carried ++ a.own.take j)) ++
                  proj (entries ((a.own.take (k - a.carried.length)).drop j)) := by
                dsimp only [sp]
                conv_lhs => rw [htk_eq, hsub_tk, ← List.append_assoc, entries_append]
                simp [proj, List.filterMap_append]
              have h2 := hsp_pre_start (proj (entries (a.carried ++ a.own.take j))).length
                (by rw [hsp_j]; simp)
              rwa [hsp_j, List.take_left] at h2
            have hnao_j : activeOpen (a.carried ++ a.own.take j) = false := by
              have h1 : a.carried ++ a.own.take j = a.log.take (a.carried.length + j) := by
                unfold Conn.log
                rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              rw [h1]; exact hnao_pre (a.carried.length + j) (by omega)
            have hproc : x.d.action = .process :=
              hown_rx_start_proc pre_xs a rest hsp j x m hj hph_j hnao_j
            -- Now `EventOk` at `(proj (entries (a.carried ++ a.own.take j)), .received x)` gives `x.seg.isSyn = true`!
            have hsp_pref : ∃ tl_s, a.proto = sp ++ tl_s := by
              refine ⟨proj (entries (a.log.drop k)), ?_⟩
              unfold Conn.proto
              conv_lhs => rw [← List.take_append_drop k a.log, entries_append]
              simp [sp, proj, List.filterMap_append]
            obtain ⟨tl_s, htl_s⟩ := hsp_pref
            have hsp_x : sp = proj (entries (a.carried ++ a.own.take j)) ++ [.received x] ++
                proj (entries ((a.own.take (k - a.carried.length)).drop (j + 1))) := by
              have h1 : a.own.take (k - a.carried.length) =
                  a.own.take j ++ [.entry (.received x m)] ++
                    (a.own.take (k - a.carried.length)).drop (j + 1) := by
                have htake_s : (a.own.take (k - a.carried.length)).take (j + 1) =
                    a.own.take j ++ [.entry (.received x m)] := by
                  rw [List.take_add_one, List.getElem?_take_of_lt hjlt_k, hj, Option.toList_some,
                    List.take_take, Nat.min_eq_left (Nat.le_of_lt hjlt_k)]
                conv_lhs => rw [← List.take_append_drop (j + 1) (a.own.take (k - a.carried.length)), htake_s]
              dsimp only [sp]
              conv_lhs => rw [htk_eq, h1, ← List.append_assoc, ← List.append_assoc, entries_append, entries_append]
              simp [entries, proj, List.filterMap_append, Entry.event?]
            have hwp_x : (proj (entries (a.carried ++ a.own.take j)), Event.received x) ∈ withPrefix a.proto := by
              set pre_p := proj (entries (a.carried ++ a.own.take j))
              have hget : a.proto[pre_p.length]? = some (.received x) := by
                rw [htl_s, hsp_x, List.append_assoc, List.append_assoc,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                rfl
              have h2 := Uniq.mem_withPrefix_of_getElem? a.proto hget
              rw [show a.proto.take pre_p.length = pre_p from by
                rw [htl_s, hsp_x, List.append_assoc, List.append_assoc, List.take_left]] at h2
              exact h2
            have hev_x := hv_a.2.2.2.2.2.2.2.2.2.2 _ hwp_x
            have hact_x := hev_x.received_action
            have hsyn_x : x.seg.isSyn = true := by
              split at hact_x
              · rw [hproc] at hact_x; cases hact_x
              · unfold ActionOk at hact_x
                simp only [hph_j, bne_self_eq_false, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte] at hact_x
                by_cases h1 : x.seg.header.flags.ack = true
                · simp only [h1, ↓reduceIte, hproc] at hact_x; split at hact_x <;> cases hact_x
                · simp only [h1, ↓reduceIte] at hact_x
                  by_cases h2 : x.seg.header.flags.rst = true
                  · simp only [h2, ↓reduceIte, hproc] at hact_x; cases hact_x
                  · simp only [h2, ↓reduceIte] at hact_x
                    by_cases h3 : x.seg.header.flags.syn = true
                    · exact h3
                    · simp only [h3, ↓reduceIte, hproc] at hact_x; cases hact_x
            -- Contradicts `peerSyn sp = none`!
            have hx_in_rxs : x ∈ rxs sp := by
              rw [hsp_x]
              simp [rxs, List.filterMap_append, Event.rx?]
            have hfind_ne : (rxs sp).find? (fun r => r.seg.isSyn && r.d.action == .process) ≠ none := by
              intro hf
              have := List.find?_eq_none.mp hf x hx_in_rxs
              simp [hsyn_x, hproc] at this
            exact hfind_ne hps_none
          have hno_rx : ∀ x m, Entry.received x m ∉ entries (a.log.take k) := by
            intro x m hm
            rw [htk_eq, entries_append, List.mem_append] at hm
            rcases hm with h1 | h2
            · exact hcar_none.2 x m h1
            · exact hown_no_rx x m h2
          -- Now `sp` has NO `.received` events (since `ShapeOk` rules out `.wire (.received _)`),
          -- so `owedReplies` is `[]` on every prefix of `sp`, hence no `.sent` event can exist in `sp`!
          have hsp_no_rx_ev : ∀ r, Event.received r ∉ sp := by
            intro r hr
            obtain ⟨ent, hent, hev_eq⟩ := List.mem_filterMap.mp hr
            cases ent with
            | received r' m =>
              simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hev_eq
              subst hev_eq
              exact hno_rx r' m hent
            | wire w =>
              simp only [Entry.event?, Option.some.injEq] at hev_eq
              subst hev_eq
              have hent_log : Entry.wire (.received r) ∈ entries a.log := by
                have h1 : a.log = a.log.take k ++ a.log.drop k := (List.take_append_drop k a.log).symm
                rw [h1, entries_append]
                exact List.mem_append_left _ hent
              exact htr_a.1 _ hent_log
            | user _ c => cases c <;> simp [Entry.event?] at hev_eq
            | _ => simp [Entry.event?] at hev_eq
          have hno_tx : ∀ x m, Entry.sent x m ∉ entries (a.log.take k) := by
            intro x m hm
            have hx_sp : Event.sent x ∈ sp :=
              List.mem_filterMap.mpr ⟨.sent x m, hm, rfl⟩
            obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hx_sp
            have hidx_lt := (List.getElem?_eq_some_iff.mp hidx).1
            have hsp_pref : ∃ tl_s, a.proto = sp ++ tl_s := by
              refine ⟨proj (entries (a.log.drop k)), ?_⟩
              unfold Conn.proto
              conv_lhs => rw [← List.take_append_drop k a.log, entries_append]
              simp [sp, proj, List.filterMap_append]
            obtain ⟨tl_s, htl_s⟩ := hsp_pref
            have hwp_tx : (sp.take idx, Event.sent x) ∈ withPrefix a.proto := by
              have h1 : a.proto[idx]? = some (.sent x) := by
                rw [htl_s, List.getElem?_append_left hidx_lt]; exact hidx
              have h2 := Uniq.mem_withPrefix_of_getElem? a.proto h1
              rw [show a.proto.take idx = sp.take idx from by
                rw [htl_s, List.take_append_of_le_length (Nat.le_of_lt hidx_lt)]] at h2
              exact h2
            have hev_tx := hv_a.2.2.2.2.2.2.2.2.2.2 (sp.take idx, .sent x) hwp_tx
            have hsr := hev_tx.2.2.2.2.2.2.2.1
            have hph_idx := hsp_pre_start idx (Nat.le_of_lt hidx_lt)
            by_cases hsyn : x.seg.header.flags.syn = true
            · have hmem_syn : x.seg ∈ ourSyns sp := by
                unfold ourSyns txs
                rw [List.mem_filter]
                exact ⟨List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨.sent x, hx_sp, rfl⟩, rfl⟩, hsyn⟩
              rw [hos_nil] at hmem_syn; cases hmem_syn
            · by_cases hrst : x.seg.header.flags.rst = true
              · have how : owedReplies a.agreed (sp.take idx) = [] := by
                  have hgo_ow : ∀ (acc xs : List Event), (∀ r, Event.received r ∉ xs) →
                      (withPrefixAux acc xs).foldl (owedStep a.agreed) [] = [] := by
                    intro acc xs
                    induction xs generalizing acc with
                    | nil => intro _; rfl
                    | cons e0 r0 ih0 =>
                      intro hnr
                      simp only [withPrefixAux, List.foldl_cons]
                      have hstep : owedStep a.agreed [] (acc, e0) = [] := by
                        cases e0 with
                        | received r => exact absurd List.mem_cons_self (hnr r)
                        | sent _ => simp [TcpProtoSpec.owedStep, removeAnsweredRst]
                        | _ => rfl
                      rw [hstep]
                      exact ih0 (acc ++ [e0]) (fun r hr => hnr r (List.mem_cons_of_mem _ hr))
                  exact hgo_ow [] (sp.take idx) (fun r hr => hsp_no_rx_ev r (List.mem_of_mem_take hr))
                have h1 := hsr.2.2.1
                rw [how] at h1
                have hab := (h1 hrst).1
                simp [abortMayRst, synced, hph_idx] at hab
              · have hsync := (hsr.2.2.2.2.2.2.1 (Bool.eq_false_iff.mpr hsyn) (Bool.eq_false_iff.mpr hrst)).1
                simp [synced, hph_idx] at hsync
          exact ⟨hno_tx, hno_rx⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact ha_log
      · cases rest with
        | nil => cases hcr
        | cons d rest' =>
          have hpair_da : d.start ≠ .fresh → d.start ≠ .listen → d.pair = a.pair := by
            intro hnf hnl
            rcases hPy.1 with h | ⟨h | h, _⟩
            · exact h
            · exact absurd h hnl
            · exact absurd h hnf
          refine ih (some a) (pre_xs ++ [a]) (by rw [hsp]; simp)
            (fun b hb' => by
              cases hb'
              refine ⟨ha_log.1, ha_log.2, ha_log_start, fun a' r' heq hreop => ?_⟩
              cases heq
              refine ⟨hpair_da (by rw [hreop]; simp) (by rw [hreop]; simp), ?_⟩
              obtain ⟨net_a, hnet_a, -, -⟩ := hOkAll a ha_mem
              have hrop := hRey.1 hreop net_a hnet_a
              obtain ⟨x', _, _, hx', hx'_reop, -, -, -, -⟩ := hrop.2.2.1
              have hfol_d := hLy.1.2.2
              rw [show d.toConn.start = d.start from rfl, hreop] at hfol_d
              obtain ⟨x0, _, m0, ha_gl, -⟩ := hfol_d
              have ha_ne : a.log ≠ [] := by intro h0; rw [h0] at ha_gl; cases ha_gl
              have ha_sp : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                have h1 := List.dropLast_append_getLast ha_ne
                have h2 : a.log.getLast? = some (a.log.getLast ha_ne) := List.getLast?_eq_getLast_of_ne_nil ha_ne
                have h3 : a.log.getLast ha_ne = .entry (.received x0 m0) := Option.some.inj (h2.symm.trans ha_gl)
                rw [← h3]; exact h1.symm
              have hap : a.proto = proj (entries a.log.dropLast) ++ [.received x0] := by
                unfold Conn.proto; conv_lhs => rw [ha_sp]
                simp [entries_append, entries, proj, List.filterMap_append, Entry.event?]
              have hx_eq : x' = x0 := by rw [hap] at hx'; simp at hx'; exact hx'.symm
              rw [hx_eq] at hx' hx'_reop
              have hev_x := hrop.1.2.2.2.2.2.2.2.2.2.2 (proj (entries a.log.dropLast), .received x0)
                (by rw [hap, Uniq.withPrefix_snoc]; simp)
              have hax := hev_x.received_action
              have hno_d : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) = false := by
                cases hd : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) with
                | false => rfl
                | true => simp only [hd, ↓reduceIte] at hax; rw [hx'_reop] at hax; cases hax
              simp only [hno_d, Bool.false_eq_true, ↓reduceIte] at hax
              have hre_f := actionOk_reopen_facts hax hx'_reop
              have hps_tw : (peerSyn (proj (entries a.log.dropLast))).isSome = true ∧
                  timeWait a.agreed (proj (entries a.log.dropLast)) = true :=
                ⟨hre_f.2.1, hre_f.1⟩
              refine ⟨hps_tw.1, ?_, hev_x.2.1⟩
              have hofa : ourFinAcked a.agreed (proj (entries a.log.dropLast)) = true := by
                have htw := hps_tw.2
                unfold timeWait at htw
                simp only [Bool.and_eq_true] at htw
                exact htw.1.2
              unfold ourFinAcked at hofa
              cases hfs : ourFinSeq (proj (entries a.log.dropLast)) with
              | none => rw [hfs] at hofa; cases hofa
              | some _ => rfl)
            hLy.2 hPy.2 hRey.2 ?_ c hcr
          intro a' r' heq
          cases heq
          have hfol := hLy.1.2.2
          rw [show d.toConn.start = d.start from rfl] at hfol
          cases hds : d.start with
          | fresh =>
            rw [hds] at hfol; rw [hfol]
            exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
              fun _ _ _ _ => ⟨fun _ _ h => (by simp [entries] at h), fun _ _ h => (by simp [entries] at h)⟩,
              rfl, fun h => by cases h⟩
          | listen =>
            rw [hds] at hfol; rw [hfol]
            obtain ⟨net_a, -, -, htr_a⟩ := hOkAll a ha_mem
            have hv_a : ValidTraceUntimed cfgOf secret net_a tolPpm a.agreed a.proto := htr_a.2.2.2.2.1
            have hSynReq_a : SynRequiresOpenOk a.agreed (entries a.log) a.start.isReopened :=
              htr_a.syn_requires_open
            have hns : d.toConn.start = nextStart a.toConn (b?.map Inc.toConn) := by
              rcases hLy.1.2.1 with h | ⟨_, hf⟩
              · exact h
              · rw [show d.toConn.start = d.start from rfl, hds] at hf; cases hf
            rw [show d.toConn.start = d.start from rfl, hds] at hns
            unfold nextStart at hns
            have startFacts :
                let n0 := ((List.range (a.log.length + 1)).filter fun n =>
                  phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0
                phase a.agreed (proj (entries (a.log.take n0))) = .start ∧
                activeOpen (a.log.take n0) = false ∧
                ended (proj (entries (a.log.take n0))) = false := by
              by_cases hard : ∃ t, a.proto.getLast? = some (.closed t (.hardIcmp true))
              · obtain ⟨t, last⟩ := hard
                obtain ⟨j, atHard, passive⟩ := passiveHardAt pre_xs a (d :: rest') hsp ha_car_ended
                  t (List.mem_of_getLast? last)
                have calls : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
                  htr_a.user_calls_state
                exact hardPassive_startPrefix hv_a calls atHard passive
              ·
                have hlast_tl :
                    (∃ x_last, a.proto.getLast? = some (.received x_last) ∧ x_last.d.action = .toListen) ∨
                    (∃ t0, a.proto.getLast? = some (.closed t0 .toListenTimeout)) := by
                  cases hgl : a.toConn.proto.getLast? with
                  | none => rw [hgl] at hns; cases hns
                  | some ev0 =>
                    rw [hgl] at hns
                    cases ev0 with
                    | received x0 =>
                      dsimp only at hns
                      split at hns
                      · rename_i htl
                        split at hns
                        · cases hns
                        · exact Or.inl ⟨x0, rfl, htl⟩
                      · split at hns <;> cases hns
                    | closed t0 c0 =>
                      cases c0 with
                      | toListenTimeout =>
                        dsimp only at hns
                        split at hns
                        · cases hns
                        · exact Or.inr ⟨t0, rfl⟩
                      | hardIcmp passive =>
                        cases passive with
                        | false => simp at hns
                        | true => exact (hard ⟨t0, hgl⟩).elim
                      | _ => cases hns
                    | _ => cases hns
                have calls : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
                  htr_a.user_calls_state
                exact startPrefix_passive_of_toListen htr_a.1 hv_a hSynReq_a calls hlast_tl
            obtain ⟨hn0_phase, hn0_nao, hn0_ne⟩ := startFacts
            set n0 := ((List.range (a.log.length + 1)).filter fun n =>
              phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0
            have hno_sr_n0 := ha_log_start n0 hn0_phase hn0_nao hn0_ne
            have hlc_no_sr :
                (∀ x m, Entry.sent x m ∉ entries (listenCarried a.agreed a.log)) ∧
                (∀ x m, Entry.received x m ∉ entries (listenCarried a.agreed a.log)) := by
              have hfilt_no : ∀ (es : List (Ev Message)),
                  (∀ x m, Entry.sent x m ∉ entries (es.filter fun
                    | .entry (.user _ c) => isListenerSetting c
                    | _ => false)) ∧
                  (∀ x m, Entry.received x m ∉ entries (es.filter fun
                    | .entry (.user _ c) => isListenerSetting c
                    | _ => false)) := by
                intro es
                induction es with
                | nil => simp [entries]
                | cons u v ihv =>
                  cases u with
                  | entry ent =>
                    cases ent with
                    | user t c =>
                      by_cases hls : isListenerSetting c = true
                      · simp [hls, entries, ihv]
                      · simp [hls, ihv]
                    | _ => simp [ihv]
                  | _ => simp [ihv]
              unfold listenCarried startPrefix
              rw [entries_append]
              exact ⟨fun x m hm => by
                rw [List.mem_append] at hm
                rcases hm with h1 | h2
                · exact hno_sr_n0.1 x m h1
                · exact (hfilt_no _).1 x m h2,
              fun x m hm => by
                rw [List.mem_append] at hm
                rcases hm with h1 | h2
                · exact hno_sr_n0.2 x m h1
                · exact (hfilt_no _).2 x m h2⟩
            have carryEq : listenCarried a.agreed a.log = startPrefix a.agreed a.log ++
                settingsCarried (a.log.drop (startPrefix a.agreed a.log).length) := by
              unfold listenCarried settingsCarried
              apply congrArg (fun tail => startPrefix a.agreed a.log ++ tail)
              apply List.filter_congr
              intro e _
              cases e with
              | entry en => cases en <;> rfl
              | _ => rfl
            have carriedLive : ended (proj (entries (listenCarried a.agreed a.log))) = false := by
              rw [carryEq, entries_append, Uniq.proj_append, settingsCarried_proj, List.append_nil]
              exact hn0_ne
            refine ⟨fun x m hm => absurd hm (hlc_no_sr.1 x m),
              fun x m hm => absurd hm (hlc_no_sr.2 x m), fun k _ _ _ => ?_,
              carriedLive, fun h => by cases h⟩
            have hsub : ∀ ent ∈ entries ((listenCarried a.agreed a.log).take k),
                ent ∈ entries (listenCarried a.agreed a.log) := by
              intro ent hent
              have h1 : listenCarried a.agreed a.log =
                  (listenCarried a.agreed a.log).take k ++ (listenCarried a.agreed a.log).drop k :=
                (List.take_append_drop k _).symm
              rw [h1, entries_append]
              exact List.mem_append_left _ hent
            exact ⟨fun x m hm => hlc_no_sr.1 x m (hsub _ hm),
              fun x m hm => hlc_no_sr.2 x m (hsub _ hm)⟩
          | reopened =>
            rw [hds] at hfol
            obtain ⟨x0, y0, m0, ha_gl, hcar_d⟩ := hfol
            have hpair_eq := hpair_da (by rw [hds]; simp) (by rw [hds]; simp)
            rw [hcar_d.2, hpair_eq]
            have ha_mem_e : Entry.received x0 m0 ∈ entries a.log := by
              have h1 := List.mem_of_getLast? ha_gl
              have hgo_e : ∀ (es : List (Ev Message)), Ev.entry (.received x0 m0) ∈ es →
                  Entry.received x0 m0 ∈ entries es := by
                intro es
                induction es with
                | nil => intro h; cases h
                | cons u v ihv =>
                  intro h
                  rcases List.mem_cons.mp h with rfl | hr
                  · exact List.mem_cons_self
                  · cases u <;> simp [entries, ihv hr]
              exact hgo_e a.log h1
            have ha_x0 := ha_log.2 x0 m0 ha_mem_e
            obtain ⟨net_a, hnet_a, -, -⟩ := hOkAll a ha_mem
            have hrop := hRey.1 hds net_a hnet_a
            obtain ⟨x', y', tl', hx', hx'_reop, hop, -, -, har⟩ := hrop.2.2.1
            have hxe : x' = x0 := by
              have ha_p : a.proto.getLast? = some (.received x0) := by
                have hne : a.log ≠ [] := by intro h0; rw [h0] at ha_gl; cases ha_gl
                have hsp' : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                  have h1 := List.dropLast_append_getLast hne
                  have h2 := List.getLast?_eq_getLast_of_ne_nil hne
                  have h3 : a.log.getLast hne = .entry (.received x0 m0) :=
                    Option.some.inj (h2.symm.trans ha_gl)
                  rw [← h3]; exact h1.symm
                unfold Conn.proto
                conv_lhs => rw [hsp']
                simp [entries_append, entries, proj, List.filterMap_append, Entry.event?]
              rw [ha_p] at hx'; cases hx'; rfl
            have hye : y' = y0 := by
              have hd_p : d.proto = .received y0 :: proj (entries d.own) := by
                unfold Conn.proto Conn.log
                rw [hcar_d.2, entries_append, Uniq.proj_append, reopenCarried_proj]
                rfl
              rw [hd_p] at hop; cases hop; rfl
            subst x'; subst y'
            have hseg : y0.seg = x0.seg := by unfold Rx.seg; rw [har]
            have hy0_syn : y0.seg.isSyn = true := by
              have hne : a.proto ≠ [] := by intro h0; rw [h0] at hx'; cases hx'
              obtain ⟨init, last, hsp'⟩ := (List.eq_nil_or_concat a.proto).resolve_left hne
              rw [List.concat_eq_append] at hsp'
              have : a.proto.getLast? = some last := by rw [hsp']; simp
              rw [hx'] at this; cases this
              have hev_x := hrop.1.2.2.2.2.2.2.2.2.2.2 (init, .received x0)
                (by rw [hsp', Uniq.withPrefix_snoc]; simp)
              have hax := hev_x.received_action
              have hno_disc_x : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) = false := by
                cases hd : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net_a.localGroup)) with
                | false => rfl
                | true => simp only [hd, ↓reduceIte] at hax; rw [hx'_reop] at hax; cases hax
              simp only [hno_disc_x, Bool.false_eq_true, ↓reduceIte] at hax
              have initial := (actionOk_reopen_facts hax hx'_reop).2.2.1
              rw [hseg]
              simp only [Segment.isInitialSyn, Bool.and_eq_true] at initial
              exact initial.1
            have hy0_syn_proc : y0.seg.isSyn = true ∧ y0.d.action = .process := ⟨hy0_syn, hcar_d.1⟩
            have quiet := no_wire_entries_of_proj_eq_nil (settingsCarried_proj a.log)
            refine ⟨?_, ?_, ?_, ?_, fun h => by cases h⟩
            · intro x m hx
              rw [reopenCarried, entries_append, List.mem_append] at hx
              rcases hx with hx | hx
              · exact (quiet.1 x m hx).elim
              · simp [entries] at hx
            · intro x m hm
              rw [reopenCarried, entries_append, List.mem_append] at hm
              rcases hm with hm | hm
              · exact (quiet.2 x m hm).elim
              · simp only [entries, List.mem_singleton, Entry.received.injEq] at hm
                obtain ⟨rfl, rfl⟩ := hm
                rw [hseg]
                exact ha_x0
            · intro k hk _ _
              by_cases inside : k ≤ (settingsCarried a.log).length
              · rw [reopenCarried, List.take_append_of_le_length inside]
                exact no_wire_entries_of_proj_eq_nil (proj_entries_take_eq_nil k (settingsCarried_proj _))
              · have le : (reopenCarried a.log y0 m0).length ≤ k := by
                  simp [reopenCarried]
                  omega
                rw [List.take_of_length_le le, reopenCarried_proj] at hk
                simp only [phase, peerSyn, rxs, List.filterMap_cons,
                  List.filterMap_nil, Event.rx?, List.find?_cons,
                  hy0_syn_proc.1, hy0_syn_proc.2, beq_self_eq_true, Bool.and_self,
                  Option.isSome_some] at hk
                split at hk <;> simp at hk
            · rw [reopenCarried_proj]
              simp [ended, withPrefix, withPrefixAux, hy0_syn_proc.2]
          | resumed r =>
            rw [hds] at hfol
            obtain ⟨b_c, hb_eq, hcar_d, hag_d, -⟩ := hfol
            cases b? with
            | none => simp at hb_eq
            | some b =>
              simp only [Option.map_some, Option.some.injEq] at hb_eq
              subst hb_eq
              have ⟨hb1, hb2, hb_start, hbpair⟩ := hb b rfl
              have ha_reop : a.start = .reopened := by
                have hns : d.toConn.start = nextStart a.toConn (some b.toConn) := by
                  rcases hLy.1.2.1 with h | ⟨_, hf⟩
                  · exact h
                  · rw [show d.toConn.start = d.start from rfl, hds] at hf; cases hf
                rw [show d.toConn.start = d.start from rfl, hds] at hns
                unfold nextStart at hns
                cases hgl : a.toConn.proto.getLast? with
                | none => rw [hgl] at hns; cases hns
                | some ev0 =>
                  rw [hgl] at hns
                  cases ev0 with
                  | received x0 =>
                    dsimp only at hns
                    split at hns
                    · split at hns
                      · assumption
                      · cases hns
                    · split at hns <;> cases hns
                  | closed _ c0 =>
                    cases c0 with
                    | toListenTimeout =>
                      dsimp only at hns
                      split at hns
                      · assumption
                      · cases hns
                    | hardIcmp passive => cases passive <;> simp at hns
                    | _ => cases hns
                  | _ => cases hns
              have ⟨hb_pair_eq, hb_ps, hb_of, hb_ended⟩ := hbpair a (d :: rest') rfl ha_reop
              have hpair_db : d.pair = b.pair :=
                (hpair_da (by rw [hds]; simp) (by rw [hds]; simp)).trans hb_pair_eq
              rw [hcar_d, hpair_db]
              have hdrop_sub : ∀ ent ∈ entries b.log.dropLast, ent ∈ entries b.log := by
                intro ent hent
                have hne : b.log ≠ [] := by intro h0; rw [h0] at hent; cases hent
                have hsp' : b.log = b.log.dropLast ++ [b.log.getLast hne] :=
                  (List.dropLast_append_getLast hne).symm
                rw [hsp', entries_append]
                exact List.mem_append_left _ hent
              have quiet := no_wire_entries_of_proj_eq_nil (settingsCarried_proj a.own)
              refine ⟨?_, ?_, ?_, by rw [resumeCarried_proj]; exact hb_ended, ?_⟩
              · intro x m hm
                rw [resumeCarried, entries_append, List.mem_append] at hm
                exact hm.elim (fun h => hb1 x m (hdrop_sub _ h)) (fun h => (quiet.1 x m h).elim)
              · intro x m hm
                rw [resumeCarried, entries_append, List.mem_append] at hm
                exact hm.elim (fun h => hb2 x m (hdrop_sub _ h)) (fun h => (quiet.2 x m h).elim)
              · intro k hk hnao hne
                by_cases inside : k ≤ b.log.dropLast.length
                · have heq : (resumeCarried b.log a.own).take k =
                      b.log.take (min k (b.log.length - 1)) := by
                    rw [resumeCarried, List.take_append_of_le_length inside, List.dropLast_eq_take, List.take_take]
                  rw [heq, hag_d] at hk
                  rw [heq] at hnao hne ⊢
                  exact hb_start _ hk hnao hne
                · have heq : (resumeCarried b.log a.own).take k =
                      b.log.dropLast ++ (settingsCarried a.own).take (k - b.log.dropLast.length) := by
                    rw [resumeCarried, List.take_append, List.take_of_length_le (by omega)]
                  rw [heq, entries_append, Uniq.proj_append,
                    proj_entries_take_eq_nil _ (settingsCarried_proj _), List.append_nil, hag_d] at hk
                  simp only [phase, hb_ps, Bool.true_eq_false, ↓reduceIte, Bool.true_and] at hk
                  split at hk <;> simp at hk
              · intro _
                rw [resumeCarried_proj]
                exact ⟨hb_ps, hb_of⟩
  exact hgo none [] (cs nm) rfl (fun _ h => by cases h) hL hP hRe
    (fun a r heq => by
      rw [hcs] at heq; cases heq; rw [hcar0]
      exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ _ _ _ => ⟨fun _ _ h => (by simp [entries] at h), fun _ _ h => (by simp [entries] at h)⟩,
        rfl, fun h => by rw [hfresh0] at h; cases h⟩)

end ExtendHelpers

end TcpLayerTopRecoverable
