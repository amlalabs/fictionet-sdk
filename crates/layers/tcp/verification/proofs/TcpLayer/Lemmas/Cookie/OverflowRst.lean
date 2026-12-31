import TcpLayer.Lemmas.Cookie.OverflowTotal
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Effect.Cookie.SentAt

/-! # `cookie_overflow` answers nothing to a reset, at any key

RFC 4987 §3.6 answers two kinds of segment with a cookie: a bare <SYN> (a
cookie <SYN,ACK>) and the <ACK> that confirms one. A segment with RST is
neither, so `cookie_overflow` answers nothing to it and leaves the host as it
was, with or without a key (`cookie_overflow_none_of_rst`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieCongr

variable {M Bf Rn Rw Ow : Type}

/-- A segment with RST is no bare <SYN>. -/
theorem synOnly_ne_of_rst {seg : arrive.Seg} (rst : ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    TcpEffect.Cookie.synOnly seg ≠ arrive.SYN := by
  intro bits
  have hv : seg.flags.val &&& 23 = 2 := by
    have := congrArg UScalar.val bits
    unfold TcpEffect.Cookie.synOnly at this
    rw [UScalar.val_and] at this
    simpa [TcpEffect.Cookie.synOnly, arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq, arrive.FIN_eq]
      using this
  have hr : seg.flags.val &&& 4 ≠ 0 := by
    intro zero
    have ne := bne_iff_ne.mp rst
    apply ne
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    simpa [arrive.RST_eq] using zero
  have bit := congrArg (·.testBit 2) hv
  simp only [Nat.testBit_and] at bit
  have clear : seg.flags.val.testBit 2 = false := by
    revert bit; cases seg.flags.val.testBit 2 <;> decide
  apply hr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases two : i = 2
  · subst two; rw [clear]; rfl
  · have four : (4 : Nat).testBit i = false := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_two_pow]
      simp [Ne.symm two]
    rw [four, Bool.and_false]

/-- **A reset gets no answer from `cookie_overflow`**, at any key: it is no
bare <SYN> and no confirmation, so the host is left as it was. -/
theorem cookie_overflow_none_of_rst {mem : memory.Memory M Bf Rn Rw Ow}
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (network : fictionet_proto_tcp.segment.Network) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (now : U64) (mtu : U32)
    (rst : ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (none, s) := by
  apply (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded seg now mtu _).mpr
  cases keyed : s.cookies with
  | none => exact .noKey keyed
  | some codec =>
    obtain ⟨slot, hslot⟩ := TcpEffect.persistent_listener_slot_total mem network
      decoded.fields.destination_port s count fun i => (lawful.1 s.rows i).imp fun _ ⟨_, read, _⟩ => read
    cases slot with
    | none => exact .unbound keyed hslot
    | some at_ =>
      obtain ⟨ends, hends⟩ : ∃ ends,
          ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends := by
        cases network <;> exact ⟨_, rfl⟩
      have noConfirm : cookie.Tcp.cookie_of mem s ends seg now = ok none := by
        apply (TcpEffect.Cookie.cookie_of_effect mem s ends seg now _).mpr
        cases sent : s.cookieSentAt with
        | none => exact .noCookieSent sent
        | some at_ =>
          exact .wrongFlags sent (TcpLayerCookieListenSplit.confirmBits_ne_of_rst (bne_iff_ne.mp rst))
      exact .stray keyed hslot hends (synOnly_ne_of_rst rst) noConfirm

#print axioms cookie_overflow_none_of_rst

end TcpLayerCookieCongr
