import FictionetEngineDns

/-! # `lookup::count_send`, the one place proofs read it

One more send to server `server` on the lookup's transport: its TCP or UDP
send count grows by one; nothing changes for a server past the table. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- What `count_send` does. -/
inductive CountSend (p : Pending S A) (server : Usize) : Pending S A → Prop
  | outside (h : S.val ≤ server.val) : CountSend p server p
  | tcp {v n : U32} (h : server.val < S.val) (tcp : p.tcp = true)
      (read : Array.index_usize p.tcp_sends server = ok v) (inc : v + 1#u32 = ok n) :
      CountSend p server { p with tcp_sends := p.tcp_sends.set server n }
  | udp {v n : U32} (h : server.val < S.val) (udp : p.tcp = false)
      (read : Array.index_usize p.udp_sends server = ok v) (inc : v + 1#u32 = ok n) :
      CountSend p server { p with udp_sends := p.udp_sends.set server n }

/-- The effect of `lookup::count_send`. -/
theorem count_send_effect (p p' : Pending S A) (server : Usize) :
    lookup.count_send p server = ok p' ↔ CountSend p server p' := by
  unfold lookup.count_send
  by_cases hs : server < S
  · have hsv : server.val < S.val := hs
    simp only [hs, ↓reduceIte]
    by_cases htcp : p.tcp = true
    · simp only [eq_true htcp, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨v, hv, h⟩ := bind_ok_inv h
        obtain ⟨n, hn, h⟩ := bind_ok_inv h
        obtain ⟨a', ha', hav⟩ := ok_of_spec (Array.update_spec p.tcp_sends server n (by scalar_tac))
        rw [ha', bind_ok, hav, ok.injEq] at h
        subst h
        exact .tcp hsv htcp hv hn
      · intro h
        cases h with
        | outside h => omega
        | @tcp v n _ _ read inc =>
          obtain ⟨a', ha', hav⟩ := ok_of_spec (Array.update_spec p.tcp_sends server n (by scalar_tac))
          rw [read, bind_ok, inc, bind_ok, ha', bind_ok, hav]
        | udp _ udp _ _ => rw [htcp] at udp; cases udp
    · have hf : p.tcp = false := by simpa using htcp
      simp only [eq_false htcp, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨v, hv, h⟩ := bind_ok_inv h
        obtain ⟨n, hn, h⟩ := bind_ok_inv h
        obtain ⟨a', ha', hav⟩ := ok_of_spec (Array.update_spec p.udp_sends server n (by scalar_tac))
        rw [ha', bind_ok, hav, ok.injEq] at h
        subst h
        exact .udp hsv hf hv hn
      · intro h
        cases h with
        | outside h => omega
        | tcp _ tcp _ _ => exact absurd tcp htcp
        | @udp v n _ _ read inc =>
          obtain ⟨a', ha', hav⟩ := ok_of_spec (Array.update_spec p.udp_sends server n (by scalar_tac))
          rw [read, bind_ok, inc, bind_ok, ha', bind_ok, hav]
  · have hsv : S.val ≤ server.val := by scalar_tac
    simp only [hs, ↓reduceIte, ok.injEq]
    constructor
    · rintro rfl; exact .outside hsv
    · intro h
      cases h with
      | outside _ => rfl
      | tcp h _ _ _ => omega
      | udp h _ _ _ => omega

end DnsEffect.Lookup
