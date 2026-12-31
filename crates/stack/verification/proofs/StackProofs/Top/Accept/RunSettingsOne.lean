import StackProofs.Top.Accept.RunSettings

/-! # A start has one set of settings

`MadeAsRun` fixes the settings: two that both fit one start are the same, but for the sizes of UDP places that the
table does not have (`udpQueues`). So the settings of the closed statement are a function of the start, though they
stand under an exists. Each field is fixed by the text's own clause in `MadeAsAsked`, and Link's settings by the
equation of `MadeAsRun`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- One answer has one value. -/
private theorem ok_one {α : Type} {a b : α} (h : Aeneas.Std.Result.ok a = Aeneas.Std.Result.ok b) : a = b := by
  simpa using h

/-- Two settings with the same fields are one. -/
private theorem settings_one {s t : Settings} (mtu : s.mtu = t.mtu) (medium : s.medium = t.medium)
    (link : s.link = t.link) (ip : s.ip = t.ip) (messages : s.messages = t.messages) (tcp : s.tcp = t.tcp)
    (tcpPlaces : s.tcpPlaces = t.tcpPlaces) (tcpAtOpen : s.tcpAtOpen = t.tcpAtOpen)
    (tcpKey : s.tcpKey = t.tcpKey) (cookieKey : s.cookieKey = t.cookieKey) (udp : s.udp = t.udp)
    (udpPlaces : s.udpPlaces = t.udpPlaces) (udpAtOpen : s.udpAtOpen = t.udpAtOpen)
    (udpQueues : s.udpQueues = t.udpQueues) (udpStart : s.udpStart = t.udpStart)
    (udpFacts : s.udpFacts = t.udpFacts) (receiveLimit : s.receiveLimit = t.receiveLimit)
    (started : s.started = t.started) (neighbours : s.neighbours = t.neighbours)
    (neighbours6 : s.neighbours6 = t.neighbours6) : s = t := by
  cases s; cases t; simp_all

/-- Two UDP configurations with the same fields are one. -/
private theorem cfg_one {c d : UdpLayerSim.Cfg} (s4 : c.s4 = d.s4) (s6 : c.s6 = d.s6) (z4 : c.z4 = d.z4)
    (z6 : c.z6 = d.z6) (key : c.ephemeralKey = d.ephemeralKey)
    (addrs : c.addrs = d.addrs) (boot : c.boot = d.boot) : c = d := by
  cases c; cases d; simp_all

/-- The facts `UdpFactsOf` reads off one configuration are one. -/
theorem UdpFactsOf.one {o : Offsets} {c : UdpLayerSim.Cfg} {sockets : Udp.Host.Sockets} {f g : Udp.Host.Facts}
    (a : UdpFactsOf o c sockets f) (b : UdpFactsOf o c sockets g) : f = g := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := b
  cases f; cases g; simp_all

/-- The addresses three reads answer are one. -/
private theorem addresses_one {AD : Type} {inst : fictionet_layer_udp.memory.AddressList AD} {ad : AD}
    {a b : UdpEffect.AddressLists} (x : UdpEffect.ReadsAs inst ad a) (y : UdpEffect.ReadsAs inst ad b) : a = b := by
  have v4 := ok_one (x.ipv4.symm.trans y.ipv4)
  have v6 := ok_one (x.ipv6.symm.trans y.ipv6)
  have any := ok_one (x.any_ip.symm.trans y.any_ip)
  cases a; cases b; simp_all

/-- Two settings that fit one start are the same, but for UDP's places that are not there. -/
theorem MadeAsRun.one {o : Offsets} {start : PublicNetStart p state} {s t : Settings} (a : MadeAsRun o start s)
    (b : MadeAsRun o start t) : { s with udpQueues := t.udpQueues } = t := by
  obtain ⟨caps, capable, mediumS, mtuS, ipS⟩ := a.asked.device
  obtain ⟨caps', capable', mediumT, mtuT, ipT⟩ := b.asked.device
  cases ok_one (capable.symm.trans capable')
  have medium : s.medium = t.medium := mediumS.trans mediumT.symm
  have mtu : s.mtu = t.mtu := UScalar.eq_of_val_eq (by rw [mtuS, mtuT, medium])
  have ipMtu : s.ip.mtu = t.ip.mtu := UScalar.eq_of_val_eq (by rw [a.asked.ipMtu, b.asked.ipMtu, mtu])
  have ip : s.ip = t.ip := by
    rw [ipS, ipT, ipMtu, a.asked.expiry, b.asked.expiry]
  have tcp : s.tcp = t.tcp := a.asked.tcp.trans b.asked.tcp.symm
  have tcpKey : s.tcpKey = t.tcpKey := a.asked.tcpKey.trans b.asked.tcpKey.symm
  have cookieKey : s.cookieKey = t.cookieKey := a.asked.cookieKey.trans b.asked.cookieKey.symm
  have udp : s.udp = t.udp := a.asked.udp.trans b.asked.udp.symm
  have tcpPlaces : s.tcpPlaces = t.tcpPlaces := by
    obtain ⟨n, counted, places, _⟩ := a.asked.tcpPlaces
    obtain ⟨n', counted', places', _⟩ := b.asked.tcpPlaces
    cases ok_one (counted.symm.trans counted')
    exact places.trans places'.symm
  have udpPlaces : s.udpPlaces = t.udpPlaces := by
    obtain ⟨n, counted, places, _⟩ := a.asked.udpPlaces
    obtain ⟨n', counted', places', _⟩ := b.asked.udpPlaces
    cases ok_one (counted.symm.trans counted')
    exact places.trans places'.symm
  have udpStart : s.udpStart = t.udpStart := by
    obtain ⟨reads, _, s6, s4⟩ := a.asked.udpAddresses
    obtain ⟨reads', _, s6', s4'⟩ := b.asked.udpAddresses
    have addrs := addresses_one reads reads'
    refine cfg_one ?_ (s6.trans s6'.symm) (a.asked.udpSizes.1.trans b.asked.udpSizes.1.symm)
      (a.asked.udpSizes.2.trans b.asked.udpSizes.2.symm)
      (a.asked.udpKey.trans b.asked.udpKey.symm) addrs
      (ok_one (a.asked.udpBootstrap.symm.trans b.asked.udpBootstrap))
    rw [s4, s4', addrs]
  have udpFacts : s.udpFacts = t.udpFacts := UdpFactsOf.one a.asked.udpFacts (by rw [udpStart]; exact b.asked.udpFacts)
  have link : s.link = t.link := by rw [a.link, b.link, medium, mtu]
  exact settings_one mtu medium link ip (Nat.add_right_cancel (a.asked.messages.symm.trans b.asked.messages)) tcp tcpPlaces
    (ok_one (a.asked.tcpAtOpen.symm.trans b.asked.tcpAtOpen)) tcpKey cookieKey udp udpPlaces
    (ok_one (a.asked.udpAtOpen.symm.trans b.asked.udpAtOpen)) rfl udpStart udpFacts
    (a.asked.receiveLimit.trans b.asked.receiveLimit.symm) (a.asked.started.trans b.asked.started.symm)
    (a.asked.neighbours.trans b.asked.neighbours.symm) (a.asked.neighbours6.trans b.asked.neighbours6.symm)

#print axioms MadeAsRun.one

end StackAccept
