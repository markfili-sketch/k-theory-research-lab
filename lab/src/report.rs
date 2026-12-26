//! Runs each experiment, prints a summary, writes results/*.csv and charts/{en,it}/*.svg.

use crate::chart::{Curve, Svg, Two, WIDTH, curve, number, whole};
use crate::networks::{self as net, Network};
use crate::numbers as num;
use std::fmt::Write;
use std::path::Path;
use std::{fs, io};

fn save(root: &Path, file: &str, text: &str) -> io::Result<()> {
    let path = root.join(file);
    fs::create_dir_all(path.parent().unwrap())?;
    fs::write(path, text)
}

fn save_charts(root: &Path, name: &str, draw: impl Fn(usize) -> String) -> io::Result<()> {
    for (lang, dir) in ["en", "it"].iter().enumerate() {
        save(root, &format!("charts/{dir}/{name}.svg"), &draw(lang))?;
    }
    Ok(())
}

pub fn random_networks(root: &Path) -> io::Result<()> {
    let counts = net::random_networks();
    let mut csv = String::from("nodes,edge_probability,prime,generators,graphs,observed,law,standard_errors\n");
    let labels = net::DENSITIES.map(|d| (net::NODES, d.0));
    for ((nodes, label), table) in labels.into_iter().chain([(net::FOLLOW_UP, "0.1")]).zip(&counts) {
        for (row, p) in table.iter().zip(net::SMALL_PRIMES) {
            let mut worst = 0.0f64;
            for (k, &count) in row.iter().enumerate() {
                let observed = count as f64 / net::GRAPHS as f64;
                let law = if k < 4 { net::law(p, k as i32) } else { (4..12).map(|j| net::law(p, j)).sum() };
                let errors = (observed - law) / (law * (1.0 - law) / net::GRAPHS as f64).sqrt();
                let name = if k < 4 { k.to_string() } else { "4+".into() };
                writeln!(csv, "{nodes},{label},{p},{name},{count},{observed:.5},{law:.5},{errors:.2}").unwrap();
                // The normal comparison needs a few expected cases.
                if law * net::GRAPHS as f64 >= 5.0 {
                    worst = worst.max(errors.abs());
                }
            }
            println!(
                "n = {nodes}, q = {label}, p = {p}: {row:?}, largest distance from the law {worst:.1} standard errors"
            );
        }
    }
    save(root, "results/exp008.csv", &csv)?;
    save_charts(root, "exp008", |lang| random_chart(lang, &counts))
}

fn random_chart(lang: usize, counts: &[[[usize; 5]; 3]]) -> String {
    let title: Two = [
        "Dense random networks follow one law, very sparse ones do not",
        "Le reti casuali dense seguono una sola legge, quelle molto rade no",
    ];
    let note: Two = [
        "Share of networks by number of generators of the 2-part of K₀ (60 nodes, 20,000 networks each)",
        "Quota di reti per numero di generatori della parte 2 di K₀ (60 nodi, 20.000 reti per tipo)",
    ];
    let panels: [Two; 3] = [
        ["edge with probability 1/2", "arco con probabilità 1/2"],
        ["edge with probability 1/10", "arco con probabilità 1/10"],
        ["2 edges per node on average", "2 archi per nodo in media"],
    ];
    const H: f64 = 360.0;
    let (top, base) = (124.0, H - 56.0);
    let mut svg = Svg::new(H, title[lang], note[lang]);
    svg.column("one", 0.0, 74.0, 14.0, 12.0, "");
    svg.text(22.0, 73.0, "start", "", ["simulated", "simulate"][lang]);
    svg.line("mark", (118.0, 68.0), (140.0, 68.0));
    svg.text(148.0, 73.0, "start", "", ["Cohen–Lenstra law", "legge di Cohen–Lenstra"][lang]);
    let width = (WIDTH - 40.0) / 3.0;
    for (n, (table, panel)) in counts.iter().zip(panels).enumerate() {
        let left = 20.0 * n as f64 + width * n as f64;
        svg.text(left, 104.0, "start", "b", panel[lang]);
        svg.line("grid", (left, base), (left + width, base));
        for (k, &count) in table[0].iter().enumerate().take(4) {
            let share = count as f64 / net::GRAPHS as f64;
            let law = net::law(2, k as i32);
            let x = left + width * (k as f64 + 0.5) / 4.0;
            let scale = (base - top - 20.0) / 0.7;
            let percent = |v: f64| format!("{}%", number(lang, 100.0 * v, 1));
            let tip = format!(
                "{k}: {} {}, {} {}",
                percent(share),
                ["simulated", "simulate"][lang],
                percent(law),
                ["law", "legge"][lang]
            );
            svg.column("one", x - 12.0, base, 24.0, share * scale, &tip);
            svg.line("mark", (x - 17.0, base - law * scale), (x + 17.0, base - law * scale));
            svg.text(x, base - share.max(law) * scale - 9.0, "middle", "b", &percent(share));
            svg.text(x, base + 21.0, "middle", "", &k.to_string());
        }
    }
    svg.text(WIDTH / 2.0, H - 10.0, "middle", "", ["generators needed", "generatori necessari"][lang]);
    svg.finish()
}

pub fn real_networks(root: &Path) -> io::Result<()> {
    let data = root.join("data");
    if !data.is_dir() {
        println!("no folder data/: run ./get-data.sh for the real networks; stored results left unchanged");
        return Ok(());
    }
    let networks = net::FILES.iter().map(|f| net::read_network(&data, f)).collect::<io::Result<Vec<_>>>()?;
    let primes = net::primes_below(100);
    let table = net::real_networks(&networks);
    let mut csv = String::from("network,nodes,edges,prime,generators\n");
    let expected: f64 = primes.iter().map(|&p| 1.0 - net::law(p, 0)).sum();
    let spread = primes.iter().map(|&p| net::law(p, 0) * (1.0 - net::law(p, 0))).sum::<f64>().sqrt();
    let mut hits = 0;
    for (network, row) in networks.iter().zip(&table) {
        for (p, c) in primes.iter().zip(row) {
            writeln!(csv, "{},{},{},{p},{c}", network.name, network.nodes, network.edges.len()).unwrap();
        }
        let found: Vec<_> = primes.iter().zip(row).filter(|(_, c)| **c > 0).map(|(p, c)| format!("{p}:{c}")).collect();
        hits += found.len();
        println!("{}: {} nodes, {} edges, generators at {found:?}", network.name, network.nodes, network.edges.len());
    }
    let n = networks.len() as f64;
    println!("primes with at least one generator: {hits}, random law {:.1} +- {:.1}", n * expected, n.sqrt() * spread);
    save(root, "results/exp009.csv", &csv)?;

    let email = &networks[0];
    let holds = net::EMAIL_RELATIONS.iter().all(|r| email.is_relation(r));
    println!("{}: the three relations between rows hold over the integers: {holds}", email.name);
    if !holds {
        return Err(io::Error::other("EXP-009: a stated relation fails"));
    }
    let bare = email.without_loops();
    let coranks = [2, 3, 5, 7, 97].map(|p| crate::linear::corank(email.nodes, &bare, p));
    println!(
        "{} without its {} loops: generators at 2, 3, 5, 7, 97: {coranks:?}",
        email.name,
        email.edges.len() - bare.len()
    );

    let copies = net::randomized_copies(&networks[0]);
    let mut csv = String::from("prime,generators,copies,share,law\n");
    for (side, p) in [2u32, 3].into_iter().enumerate() {
        for k in 0..=copies.iter().map(|c| c[side]).max().unwrap_or(0) {
            let count = copies.iter().filter(|c| c[side] == k).count();
            let law = net::law(p, k as i32);
            writeln!(csv, "{p},{k},{count},{:.4},{law:.4}", count as f64 / copies.len() as f64).unwrap();
            println!(
                "copies of {} with {k} generators at {p}: {count} of {}, law {:.1}",
                networks[0].name,
                copies.len(),
                law * copies.len() as f64
            );
        }
    }
    save(root, "results/exp009-copies.csv", &csv)?;
    save_charts(root, "exp009", |lang| real_chart(lang, &networks, &primes, &table))
}

fn real_chart(lang: usize, networks: &[Network], primes: &[u32], table: &[Vec<usize>]) -> String {
    let title: Two =
        ["One real network stands out, at every prime", "Una rete reale si distingue, a ogni numero primo"];
    let note: Two = [
        "Each row is a network, each column a prime. The number says how many generators K₀ needs there",
        "Ogni riga è una rete, ogni colonna un numero primo. La cifra dice quanti generatori servono a K₀",
    ];
    let names: [Two; 4] = [
        ["Emails in an institute", "Email in un istituto"],
        ["Votes on Wikipedia", "Voti su Wikipedia"],
        ["File sharing, 8 August", "Scambio di file, 8 agosto"],
        ["File sharing, 4 August", "Scambio di file, 4 agosto"],
    ];
    let mut svg = Svg::new(330.0, title[lang], note[lang]);
    let x = |k: usize| 190.0 + k as f64 * 21.4;
    for (k, p) in primes.iter().enumerate() {
        svg.text(x(k), 78.0, "middle", "", &p.to_string());
    }
    for (n, (network, row)) in networks.iter().zip(table).enumerate() {
        let y = 114.0 + 56.0 * n as f64;
        svg.text(0.0, y - 3.0, "start", "b", names[n][lang]);
        svg.text(0.0, y + 15.0, "start", "", &format!("{} {}", whole(lang, network.nodes), ["nodes", "nodi"][lang]));
        for (k, &c) in row.iter().enumerate() {
            let tip = format!("{}, p = {}: {c}", names[n][lang], primes[k]);
            if c == 0 {
                svg.circle("ring", x(k), y, 5.0, &tip);
            } else {
                svg.circle("one", x(k), y, 9.0, &tip);
                svg.text(x(k), y + 5.0, "middle", "in", &c.to_string());
            }
        }
    }
    svg.finish().replace("</style>", ".k0 .in{fill:var(--k-bg);font-weight:600}</style>")
}

pub fn spectra(root: &Path) -> io::Result<()> {
    let (two, three) = (net::spectra2(40), net::spectra3(3));
    let mut csv = String::from("nodes,largest_entry,networks,spectra,spectra_with_two_groups,share\n");
    for (nodes, census) in [(2, &two), (3, &three)] {
        for &(top, networks, spectra, split) in census {
            let share = split as f64 / spectra as f64;
            writeln!(csv, "{nodes},{top},{networks},{spectra},{split},{share:.5}").unwrap();
        }
        let &(top, networks, spectra, split) = census.last().unwrap();
        println!(
            "{nodes} nodes, entries up to {top}: {networks} networks, {spectra} spectra, {split} with two or more groups ({:.1}%)",
            100.0 * split as f64 / spectra as f64
        );
    }
    save(root, "results/exp010.csv", &csv)?;
    save_charts(root, "exp010", |lang| {
        let share = |c: &(i64, usize, usize, usize)| 100.0 * c.3 as f64 / c.2 as f64;
        let last = share(two.last().unwrap());
        curve(&Curve {
            title: [
                format!(
                    "Up to 40 links per pair, {}% of spectra hide at least two different groups",
                    number(0, last, 0)
                ),
                format!(
                    "Fino a 40 legami per coppia, il {}% degli spettri nasconde almeno due gruppi diversi",
                    number(1, last, 0)
                ),
            ][lang]
                .clone(),
            note: [
                "All networks with two nodes, sorted by spectrum. K₀ separates what the spectrum joins",
                "Tutte le reti con due nodi, divise per spettro. K₀ separa ciò che lo spettro unisce",
            ][lang],
            x_name: ["largest number of links between two nodes", "massimo numero di legami tra due nodi"][lang],
            x_ticks: [0, 10, 20, 30, 40].map(|v| (f64::from(v), v.to_string())).to_vec(),
            y_ticks: [0, 5, 10, 15, 20].map(|v| (f64::from(v), format!("{v}%"))).to_vec(),
            points: two
                .iter()
                .map(|c| (c.0 as f64, share(c), format!("{}: {}%", c.0, number(lang, share(c), 1))))
                .collect(),
            reference: None,
            last: format!("{}%", number(lang, last, 1)),
        })
    })
}

pub fn artin(root: &Path) -> io::Result<()> {
    let spf = num::smallest_factors(num::LIMIT);
    let result = num::artin(num::LIMIT, &spf);
    let mut csv = String::from("bound,odd_primes,rank_two,share\n");
    for &(bound, primes, small) in &result.running {
        writeln!(csv, "{bound},{primes},{small},{:.6}", small as f64 / primes as f64).unwrap();
    }
    save(root, "results/exp011.csv", &csv)?;
    let &(_, primes, small) = result.running.last().unwrap();
    let mut csv = String::from("index,rank_of_K0,primes,share\n");
    for i in (1..10).chain([0]) {
        let (index, rank) = if i == 0 { ("10+".into(), "11+".into()) } else { (i.to_string(), (i + 1).to_string()) };
        writeln!(csv, "{index},{rank},{},{:.6}", result.index[i], result.index[i] as f64 / primes as f64).unwrap();
    }
    save(root, "results/exp011-ranks.csv", &csv)?;
    let last = small as f64 / primes as f64;
    println!(
        "odd primes below 10^7: {primes}, with K0 = Z^2: {small}, share {last:.6}, Artin's constant {:.6}",
        num::ARTIN
    );
    save_charts(root, "exp011", |lang| {
        curve(&Curve {
            title: [
                format!("K₀ is as small as possible for {}% of the primes", number(0, 100.0 * last, 1)),
                format!("K₀ è il più piccolo possibile per il {}% dei primi", number(1, 100.0 * last, 1)),
            ][lang]
                .clone(),
            note: [
                "Share of primes ℓ up to the given bound with K₀(𝔽₂[ℤ/ℓ]) ≅ ℤ²",
                "Quota dei primi ℓ fino al limite indicato con K₀(𝔽₂[ℤ/ℓ]) ≅ ℤ²",
            ][lang],
            x_name: ["primes up to", "primi fino a"][lang],
            x_ticks: (2..=7).map(|k| (f64::from(k), whole(lang, 10usize.pow(k as u32)))).collect(),
            y_ticks: [30, 35, 40, 45, 50, 55].map(|v| (f64::from(v), format!("{v}%"))).to_vec(),
            points: result
                .running
                .iter()
                .map(|&(b, n, s)| {
                    let share = 100.0 * s as f64 / n as f64;
                    ((b as f64).log10(), share, format!("{}: {}%", whole(lang, b), number(lang, share, 2)))
                })
                .collect(),
            reference: Some((
                100.0 * num::ARTIN,
                [
                    format!("Artin's constant {}%", number(0, 100.0 * num::ARTIN, 2)),
                    format!("costante di Artin {}%", number(1, 100.0 * num::ARTIN, 2)),
                ][lang]
                    .clone(),
            )),
            last: format!("{}%", number(lang, 100.0 * last, 2)),
        })
    })
}

pub fn rings(root: &Path) -> io::Result<()> {
    let spf = num::smallest_factors(num::LIMIT);
    let means = num::ring_means(num::LIMIT, &spf);
    let limit = num::ring_limit();
    let mut csv = String::from("bound,mean\n");
    for (bound, mean) in &means {
        writeln!(csv, "{bound},{mean:.6}").unwrap();
    }
    save(root, "results/exp012.csv", &csv)?;
    let last = means.last().unwrap().1;
    println!("mean number of semisimple rings, N <= 10^7: {last:.6}, limit {limit:.6}");
    save_charts(root, "exp012", |lang| {
        curve(&Curve {
            title: [
                "On average there are about two and a half semisimple rings of each size",
                "In media ci sono circa due anelli semisemplici e mezzo per ogni grandezza",
            ][lang]
                .into(),
            note: [
                "Mean number of semisimple rings with N elements, for N up to the given bound",
                "Numero medio di anelli semisemplici con N elementi, per N fino al limite indicato",
            ][lang],
            x_name: ["sizes up to", "grandezze fino a"][lang],
            x_ticks: (1..=7).map(|k| (f64::from(k), whole(lang, 10usize.pow(k as u32)))).collect(),
            y_ticks: [1.0, 1.5, 2.0, 2.5, 3.0].map(|v| (v, number(lang, v, 1))).to_vec(),
            points: means
                .iter()
                .map(|&(b, m)| ((b as f64).log10(), m, format!("{}: {}", whole(lang, b), number(lang, m, 4))))
                .collect(),
            reference: Some((
                limit,
                [format!("limit {}", number(0, limit, 4)), format!("limite {}", number(1, limit, 4))][lang].clone(),
            )),
            last: number(lang, last, 4),
        })
    })
}
