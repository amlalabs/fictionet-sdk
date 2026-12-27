import DhcpEngine.Lemmas.Server.Reply.Msg

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerEncode DhcpServerStep DhcpServerReplyMsg

namespace DhcpServerNak

theorem oct53 : oct 53#u8 = 53 := rfl
theorem oct54 : oct 54#u8 = 54 := rfl
theorem oct56 : oct 56#u8 = 56 := rfl
theorem oct61 : oct 61#u8 = 61 := rfl

theorem ofNat_toNat (c : UInt8) (n : Nat) (h : c.toNat = n) (hn : n < 256) : c = UInt8.ofNat n := by
  apply UInt8.toNat.inj
  rw [h]; simp; omega


end DhcpServerNak
