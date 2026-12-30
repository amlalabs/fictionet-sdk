import DnsName.Top.TextFinish
import DnsName.Top.ReadSpelling

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

/-- All closed labels and the open prefix in the output match the walk
so far. The loop consumes precisely a valid completion, if one exists. -/
theorem text_loop (s : Slice U8) (a : Array U8 255#usize) (start stop pos : Usize)
    {d : Dns.Name} {l : Dns.Label} (h : Written a start.val stop.val pos.val d l) :
    names.Name.from_text_loop s a start stop pos ⦃ r => Answer d l (rest s pos.val) r ⦄ := by
  have after := h.opened.after
  have inside := h.opened.inside
  have room := h.opened.room
  have size : a.val.length = 255 := a.property
  have maxLabel : names.LABEL_MAX.val = 63 := by unfold names.LABEL_MAX; rfl
  have maxName : names.NAME_MAX.val = 255 := by unfold names.NAME_MAX; rfl
  unfold names.Name.from_text_loop
  dsimp only
  split
  · have within : pos.val < s.length := by scalar_tac
    step as ⟨first, read⟩
    have prefix_ := rest_cons read
    split
    · rename_i dot
      rw [prefix_, dot, show byte 46#u8 = 46 from rfl]
      step as ⟨one, add⟩
      split
      · split
        · rw [WP.spec_ok]
          exact h.lone_dot (by scalar_tac) within
        · rw [WP.spec_ok]
          exact h.extra_dot (by scalar_tac) within (by scalar_tac)
      · have ne := mt h.empty_iff.mp (by scalar_tac)
        step as ⟨end1, inc⟩
        step as ⟨next, adv⟩
        have closed : Written a stop.val end1.val next.val (d ++ [l]) [] := by
          rw [inc, adv]
          exact h.dot ne
        step with text_loop s a stop end1 next closed as ⟨_, ans⟩
        rw [adv] at ans
        exact Answer.dot ne ans
    · rename_i notDot
      step with one_octet s pos within (read ▸ notDot) as ⟨_, result⟩
      cases result with
      | malformed bad =>
        rw [WP.spec_ok, prefix_]
        rw [prefix_] at bad
        exact Answer.malformed (byte_dot notDot) bad
      | @found b next o allowed text value advance bound =>
        rw [text]
        step as ⟨len, lenEq⟩
        split
        · rw [WP.spec_ok]
          exact Answer.overflow allowed (.inl (by have := h.count; scalar_tac))
        step as ⟨end1, inc⟩
        split
        · rw [WP.spec_ok]
          exact Answer.overflow allowed (.inr (by rw [← h.index]; have := h.count; scalar_tac))
        step as ⟨a1, write⟩
        step as ⟨tag, readTag⟩
        have count := h.opened.count (octet := b) (by simp [write])
          (readTag ▸ List.getElem?_eq_getElem _)
        step as ⟨tag1, num⟩
        step as ⟨grown, writeTag⟩
        have more : Written grown start.val end1.val next.val d (l ++ [o.value]) := by
          rw [inc, ← value]
          exact h.push (tag := tag1) advance (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (by simp [writeTag, write])
        step with text_loop s grown start end1 next more as ⟨_, ans⟩
        exact Answer.octet allowed ans
  · have empty : rest s pos.val = [] := by
      rw [← List.length_eq_zero_iff, rest_length]
      scalar_tac
    rw [empty]
    step*
    · exact h.last (by scalar_tac) (by scalar_tac)
    · exact h.empty (by scalar_tac) (by scalar_tac)
    · exact h.trailing (by scalar_tac) (by scalar_tac) (by scalar_tac)
termination_by s.length - pos.val
decreasing_by all_goals scalar_tac

end DnsName.Text
