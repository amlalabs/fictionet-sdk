import StackProofs.Top.Glue.PollPublicTcpSplitSendBytes
import TcpLayer.Effect.Ring.Wrap

/-! # The free room of a send buffer, run by run -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing
open TcpProtoSpec.HostCalls (writtenOver)

set_option autoImplicit false

namespace StackGlue.Poll

variable {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}

/-- The octet `i` places past the held ones. -/
theorem tcpTail_getElem? (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) {count i : Nat}
    (room : 0 < (law.view r.storage).length) (inside : i < count) :
    (tcpTail law r count)[i]? =
      (law.view r.storage).val[(r.start.val + r.len.val + i) % (law.view r.storage).length]? :=
  ringSlice_getElem? room inside

theorem tcpTail_length (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) (count : Nat)
    (room : 0 < (law.view r.storage).length) : (tcpTail law r count).length = count :=
  ringSlice_length _ _ _ room

/-- A shorter tail is the start of a longer one. -/
theorem tcpTail_take (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) {count whole : Nat}
    (fits : count ≤ whole) : (tcpTail law r whole).take count = tcpTail law r count := by
  unfold tcpTail
  rw [TcpLayerTopDataRing.ringSlice_take, Nat.min_eq_left fits]

/-- The two runs lent are the whole free room, in order, and the first one ends with
the room or with the storage. -/
theorem freeRuns_lent (law : PoolProofs.Lawful bR bM) {r : ring.Ring B} {first second : Slice U8}
    {back : Option (Slice U8 × Slice U8) → ring.Ring B} (wf : RingWf law r)
    (lent : ring.Ring.free_runs_mut bR bM r = ok (some (first, second), back)) :
    0 < (law.view r.storage).length ∧ first.length = tcpFirstRun law r ∧
      first.val ++ second.val = tcpTail law r ((law.view r.storage).length - r.len.val) := by
  obtain ⟨⟨half, held, start, _⟩, stored⟩ := wf
  rw [← stored] at half held start
  have tail : ∀ {here : Nat} {octets : List U8}, 0 < (law.view r.storage).length →
      here = (r.start.val + r.len.val) % (law.view r.storage).length →
      octets.length = (law.view r.storage).length - r.len.val →
      (∀ i, i < octets.length → octets[i]? = (law.view r.storage).val[(here + i) % (law.view r.storage).length]?) →
      octets = tcpTail law r ((law.view r.storage).length - r.len.val) := by
    intro here octets room place size read
    apply List.ext_getElem?
    intro i
    by_cases lt : i < octets.length
    · rw [read i lt, tcpTail_getElem? law r room (by omega), place, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [tcpTail_length law r _ room]; omega)]
  have prepare : ∀ {s : Slice U8} {room last at_ toEnd : Usize} {whole : Slice U8} {put : Slice U8 → B}
      {head tail : Slice U8} {join : Slice U8 × Slice U8 → Slice U8},
      bR.as_ref r.storage = ok s → Slice.len s - r.len = ok room → ¬ room = 0#usize →
      r.start + r.len = ok last → ring.wrap last (Slice.len s) = ok at_ →
      bM.as_mut r.storage = ok (whole, put) →
      core.slice.Slice.split_at_mut whole at_ = ok ((head, tail), join) →
      Slice.len s - at_ = ok toEnd →
      0 < (law.view r.storage).length ∧ room.val = (law.view r.storage).length - r.len.val ∧
        0 < room.val ∧ at_.val = (r.start.val + r.len.val) % (law.view r.storage).length ∧
        at_.val < (law.view r.storage).length ∧ toEnd.val = (law.view r.storage).length - at_.val ∧
        head.val = (law.view r.storage).val.take at_.val ∧ tail.val = (law.view r.storage).val.drop at_.val := by
    intro s room last at_ toEnd whole put head tail join view free nonzero held' wrap borrow cut after
    obtain rfl := Library.ok_inj ((law.as_ref r.storage).symm.trans view)
    obtain ⟨_, borrow', _⟩ := law.as_mut r.storage
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (borrow'.symm.trans borrow)
    have cap : (Slice.len (law.view r.storage)).val = (law.view r.storage).length := Slice.len_val _
    have roomVal := Library.sub_ok_val free
    have lastVal := Library.add_val held'
    have endVal := Library.sub_ok_val after
    rw [cap] at roomVal endVal
    have positive : 0 < room.val := Nat.pos_of_ne_zero fun zero => nonzero (UScalar.eq_of_val_eq zero)
    have capPos : 0 < (law.view r.storage).length := by omega
    have startLt := start capPos
    obtain ⟨w, wrap', wVal, wLt⟩ := TcpEffect.wrap_mod last (Slice.len (law.view r.storage))
      (by rw [cap]; exact capPos) (by rw [cap]; omega)
    obtain rfl := Library.ok_inj (wrap'.symm.trans wrap)
    rw [cap] at wVal wLt
    obtain ⟨_, _, _, cut', headVal, tailVal, _⟩ := split_at_mut_ok (law.view r.storage) w (Nat.le_of_lt wLt)
    obtain ⟨same, _⟩ := Library.ok_pair_inj (cut'.symm.trans cut)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨capPos, by omega, positive, by rw [wVal, lastVal], wLt, by omega, headVal, tailVal⟩
  cases (TcpEffect.free_runs_mut_effect bR bM r _).mp lent with
  | @within _ roomLen _ here toEnd _ _ head rest _ first _ _ second _ _ _ view free nonzero held' wrap borrow cut after fits lendFirst
      lendSecond _ =>
    obtain ⟨capPos, roomVal, positive, place, below, endVal, headVal, restVal⟩ :=
      prepare view free nonzero held' wrap borrow cut after
    have fitsVal : roomLen.val ≤ toEnd.val := fits
    have restLen : rest.length = (law.view r.storage).length - here.val := by
      show rest.val.length = _
      rw [restVal, List.length_drop]
    obtain ⟨_, _, _, cut1, firstVal, _, firstLen, _⟩ := split_at_mut_ok rest roomLen (by omega)
    obtain ⟨same, _⟩ := Library.ok_pair_inj (cut1.symm.trans lendFirst)
    obtain ⟨same, _⟩ := Prod.mk.inj same
    rw [same] at firstVal firstLen
    obtain ⟨_, _, _, cut2, secondVal, _⟩ := split_at_mut_ok head 0#usize (Nat.zero_le _)
    obtain ⟨same, _⟩ := Library.ok_pair_inj (cut2.symm.trans lendSecond)
    obtain ⟨same, _⟩ := Prod.mk.inj same
    rw [same] at secondVal
    have noSecond : second.val = [] := by rw [secondVal]; rfl
    refine ⟨capPos, ?_, ?_⟩
    · rw [firstLen]
      unfold tcpFirstRun
      omega
    · rw [noSecond, List.append_nil]
      refine tail capPos place (by rw [← roomVal]; exact firstLen) fun i lt => ?_
      have lt' : i < roomLen.val := by rw [← firstLen]; exact lt
      rw [firstVal, restVal, List.getElem?_take_of_lt lt', List.getElem?_drop, Nat.mod_eq_of_lt (by omega)]
  | @around _ roomLen _ here toEnd over _ _ head first _ second _ _ _ view free nonzero held' wrap borrow cut after passes wrapped
      lendSecond _ =>
    obtain ⟨capPos, roomVal, positive, place, below, endVal, headVal, restVal⟩ :=
      prepare view free nonzero held' wrap borrow cut after
    have passesVal : ¬ roomLen.val ≤ toEnd.val := passes
    have overVal := Library.sub_ok_val wrapped
    have headLen : head.length = here.val := by
      show head.val.length = _
      rw [headVal, List.length_take]
      exact Nat.min_eq_left (Nat.le_of_lt below)
    have firstLen : first.length = (law.view r.storage).length - here.val := by
      show first.val.length = _
      rw [restVal, List.length_drop]
    have overFits : over.val ≤ head.length := by omega
    obtain ⟨_, _, _, cut2, secondVal, _, secondLen, _⟩ := split_at_mut_ok head over overFits
    obtain ⟨same, _⟩ := Library.ok_pair_inj (cut2.symm.trans lendSecond)
    obtain ⟨same, _⟩ := Prod.mk.inj same
    rw [same] at secondVal secondLen
    have firstLen' : first.val.length = (law.view r.storage).length - here.val := firstLen
    have secondLen' : second.val.length = over.val := secondLen
    refine ⟨capPos, ?_, ?_⟩
    · rw [firstLen]
      unfold tcpFirstRun
      omega
    · refine tail capPos place (by rw [List.length_append]; omega) fun i lt => ?_
      rw [List.length_append] at lt
      by_cases inFirst : i < first.val.length
      · rw [List.getElem?_append_left inFirst, restVal, List.getElem?_drop, Nat.mod_eq_of_lt (by omega)]
      · rw [List.getElem?_append_right (by omega), secondVal, headVal, List.getElem?_take_of_lt (by omega),
          List.getElem?_take_of_lt (by omega)]
        congr 1
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega

/-- A run holds what was written over all of it, and the second run is not reached. -/
theorem writtenOver_runs {first second written : Slice U8} (length : written.length = first.length) :
    writtenOver first written.val = written ∧
      writtenOver second (written.val.drop first.length) = second := by
  have same : written.val.length = first.val.length := length
  constructor <;> apply Slice.ext <;> simp only [writtenOver, Slice.from_val]
  · rw [List.take_of_length_le (Nat.le_of_eq same), List.drop_eq_nil_of_le (Nat.le_of_eq same.symm),
      List.append_nil]
  · rw [List.drop_eq_nil_of_le (Nat.le_of_eq length)]
    simp

/-- What the caller put in the first run is there, and nothing else moved. -/
theorem freeRuns_filled (law : PoolProofs.Lawful bR bM) {r : ring.Ring B} {first second written : Slice U8}
    {back : Option (Slice U8 × Slice U8) → ring.Ring B} (wf : RingWf law r)
    (lent : ring.Ring.free_runs_mut bR bM r = ok (some (first, second), back))
    (length : written.length = first.length) :
    TcpRoomFilled law r (back (some (written, second))) written := by
  obtain ⟨room, run, _⟩ := freeRuns_lent law wf lent
  obtain ⟨whole, rest⟩ := writtenOver_runs (second := second) length
  obtain ⟨o, back', lent', _, at_⟩ := free_runs_write_spec law r written.val wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent')
  obtain ⟨o', back'', lent'', after, shape, _, _, held, _⟩ :=
    TcpLayerTopDataSendRoom.free_runs_write_ring law r written wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans lent'')
  have at_ := at_ first second rfl
  dsimp only at at_ shape
  change first.length = _ at run
  rw [whole, rest] at shape
  change (_ ∧ _ ∧ _ ∧ _) at at_
  simp only [show first.val.length = first.length from rfl, whole, rest] at at_
  subst shape
  obtain ⟨ring, _, size, read⟩ := at_
  set here := (r.start.val + r.len.val) % (law.view r.storage).length with hereEq
  have hereLt : here < (law.view r.storage).length := Nat.mod_lt _ room
  have len : written.val.length = written.length := rfl
  have fit : written.length ≤ (law.view r.storage).length - r.len.val ∧
      written.length ≤ (law.view r.storage).length - here := by
    rw [length, run]
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have c1 : min written.val.length ((law.view r.storage).length - r.len.val) = written.length :=
    Nat.min_eq_left fit.1
  have c2 : min written.length ((law.view r.storage).length - here) = written.length := Nat.min_eq_left fit.2
  simp only [c1, c2, Nat.sub_self, Nat.not_lt_zero, ↓reduceIte] at read
  refine ⟨ring, size, held, ?_, fun p inside out => ?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases lt : i < written.length
    · have place : (back (some (written, second))).start.val + (back (some (written, second))).len.val =
          r.start.val + r.len.val := by rw [ring]
      rw [tcpTail_getElem? law _ (by rw [size]; exact room) lt, place, size, Nat.add_mod, ← hereEq,
        Nat.mod_eq_of_lt (show i < (law.view r.storage).length by omega), Nat.mod_eq_of_lt (by omega),
        read _ (by omega), ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
    · rw [List.getElem?_eq_none (by rw [tcpTail_length law _ _ (by rw [size]; exact room)]; omega),
        List.getElem?_eq_none (by omega)]
  · rw [read p inside, ite_eq_right out]

/-- Counting `count` more octets adds the ones that lie past the held ones. -/
theorem ringBytes_counted (law : PoolProofs.Lawful bR bM) {r r' : ring.Ring B} {count : Nat}
    (storage : r'.storage = r.storage) (start : r'.start = r.start)
    (len : r'.len.val = r.len.val + count) :
    ringBytes law r' = ringBytes law r ++ tcpTail law r count := by
  unfold ringBytes tcpTail ringSlice
  rw [storage, start, len]
  split
  · rfl
  · rw [List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.add_assoc]

end StackGlue.Poll
