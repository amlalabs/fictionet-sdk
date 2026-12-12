use net::socket::{dhcpv4, dns};

#[derive(Default)]
struct Services {
    dns_queries: Vec<dns::QueryHandle>,
}

impl Services {
    fn new(_: &HostConfig) -> Self {
        Self::default()
    }
}

impl ServiceTiming for Services {
    fn poll(&mut self, _: &mut SocketSet<'static>, _: Instant) -> bool {
        false
    }

    fn wake(&mut self) -> Option<i64> {
        None
    }
}

impl Host {
    fn service_dhcp_socket(&mut self) -> usize {
        let handle = self.sockets.add(dhcpv4::Socket::new());
        self.add(handle)
    }

    fn service_dhcp_lease(&mut self, socket: usize) -> Option<Lease> {
        let handle = self.handles[socket];
        let event = self
            .sockets
            .get_mut::<dhcpv4::Socket<'static>>(handle)
            .poll()?;
        let dhcpv4::Event::Configured(config) = event else {
            return None;
        };
        let address = config.address;
        let router = config.router;
        let dns_servers: Vec<IpAddr> = config.dns_servers.iter().map(|a| IpAddr::V4(*a)).collect();
        self.iface.update_ip_addrs(|addrs| {
            addrs.clear();
            let _ = addrs.push(IpCidr::new(
                IpAddress::Ipv4(address.address()),
                address.prefix_len(),
            ));
        });
        if let Some(router) = router {
            let _ = self.iface.routes_mut().add_default_ipv4_route(router);
        }
        Some(Lease {
            address: (IpAddr::V4(address.address()), address.prefix_len()),
            router: router.map(IpAddr::V4),
            dns: dns_servers,
        })
    }

    fn service_dns_socket(&mut self, servers: &[IpAddr]) -> usize {
        let servers: Vec<IpAddress> = servers.iter().map(|s| to_net(*s)).collect();
        let slots: Vec<Option<dns::DnsQuery>> = (0..4).map(|_| None).collect();
        let socket = dns::Socket::new(&servers, slots);
        let handle = self.sockets.add(socket);
        self.add(handle)
    }

    fn service_dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String> {
        let handle = self.handles[socket];
        let kind = if v6 {
            net::wire::DnsQueryType::Aaaa
        } else {
            net::wire::DnsQueryType::A
        };
        let cx = self.iface.context();
        let query = self
            .sockets
            .get_mut::<dns::Socket<'static>>(handle)
            .start_query(cx, name, kind)
            .map_err(|e| format!("{e:?}"))?;
        self.services.dns_queries.push(query);
        Ok(self.services.dns_queries.len() - 1)
    }

    fn service_dns_answer(&mut self, socket: usize, query: usize) -> Answer {
        let handle = self.handles[socket];
        let query = self.services.dns_queries[query];
        match self
            .sockets
            .get_mut::<dns::Socket<'static>>(handle)
            .get_query_result(query)
        {
            Ok(addresses) => Answer::Addresses(addresses.into_iter().map(from_net).collect()),
            Err(dns::GetQueryResultError::Pending) => Answer::Pending,
            Err(_) => Answer::Failed,
        }
    }
}
