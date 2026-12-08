import math
import random
import tkinter as tk
from tkinter import messagebox


def bernstein(n, i, t):
    return math.comb(n, i) * (t ** i) * ((1.0 - t) ** (n - i))


def evaluate_bezier_surface(grid, steps_u, steps_v):
    if not grid or not grid[0]:
        return []
    n = len(grid) - 1
    m = len(grid[0]) - 1
    surf = []
    for iu in range(steps_u + 1):
        u = iu / steps_u
        row = []
        for iv in range(steps_v + 1):
            v = iv / steps_v
            sx, sy, sz = 0.0, 0.0, 0.0
            for i in range(n + 1):
                bu = bernstein(n, i, u)
                for j in range(m + 1):
                    bv = bernstein(m, j, v)
                    w = bu * bv
                    px, py, pz = grid[i][j]
                    sx += px * w
                    sy += py * w
                    sz += pz * w
            row.append((sx, sy, sz))
        surf.append(row)
    return surf


def v_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def v_scale(a, s):
    return (a[0] * s, a[1] * s, a[2] * s)


def grid_to_mesh(grid):
    rows = len(grid)
    cols = len(grid[0]) if rows > 0 else 0
    if rows < 2 or cols < 2:
        return [], []
    verts = []
    for i in range(rows):
        for j in range(cols):
            verts.append(grid[i][j])
    faces = []
    for i in range(rows - 1):
        for j in range(cols - 1):
            v00 = i * cols + j
            v01 = i * cols + (j + 1)
            v11 = (i + 1) * cols + (j + 1)
            v10 = (i + 1) * cols + j
            faces.append([v00, v01, v11, v10])
    return verts, faces


def doo_sabin_step(verts, faces):
    if not verts or not faces:
        return verts, faces

    new_verts = []
    face_point_map = {}
    f_faces = []

    for f_idx, face in enumerate(faces):
        k = len(face)
        center = (0.0, 0.0, 0.0)
        for vid in face:
            center = v_add(center, verts[vid])
        center = v_scale(center, 1.0 / k)

        f_poly = []
        for idx_in_f in range(k):
            v_curr = face[idx_in_f]
            v_prev = face[(idx_in_f - 1) % k]
            v_next = face[(idx_in_f + 1) % k]

            e_prev = v_scale(v_add(verts[v_curr], verts[v_prev]), 0.5)
            e_next = v_scale(v_add(verts[v_curr], verts[v_next]), 0.5)

            fp = v_scale(v_add(v_add(verts[v_curr], e_prev), v_add(e_next, center)), 0.25)
            new_id = len(new_verts)
            new_verts.append(fp)
            face_point_map[(f_idx, v_curr)] = new_id
            f_poly.append(new_id)
        f_faces.append(f_poly)

    edge_records = {}
    for f_idx, face in enumerate(faces):
        k = len(face)
        for i in range(k):
            u = face[i]
            v = face[(i + 1) % k]
            key = tuple(sorted((u, v)))
            edge_records.setdefault(key, []).append((f_idx, u, v))

    e_faces = []
    for key, adj in edge_records.items():
        if len(adj) == 2:
            (f1, u1, v1), (f2, u2, v2) = adj
            p1 = face_point_map[(f1, u1)]
            p2 = face_point_map[(f1, v1)]
            p3 = face_point_map[(f2, u2)]
            p4 = face_point_map[(f2, v2)]
            e_faces.append([p1, p2, p3, p4])

    vert_to_faces = {}
    for f_idx, face in enumerate(faces):
        k = len(face)
        for i in range(k):
            v_curr = face[i]
            v_next = face[(i + 1) % k]
            vert_to_faces.setdefault(v_curr, []).append((f_idx, v_next))

    v_faces = []
    for v_id, incident in vert_to_faces.items():
        if len(incident) < 3:
            continue
        ordered = []
        curr_f, next_v = incident[0]
        visited = set()
        while len(ordered) < len(incident) and curr_f not in visited:
            visited.add(curr_f)
            ordered.append(face_point_map[(curr_f, v_id)])
            found = False
            for cand_f, _ in incident:
                if cand_f != curr_f and next_v in faces[cand_f]:
                    f_list = faces[cand_f]
                    pos = f_list.index(v_id)
                    curr_f = cand_f
                    next_v = f_list[(pos + 1) % len(f_list)]
                    found = True
                    break
            if not found:
                break
        if len(ordered) >= 3:
            v_faces.append(ordered)

    return new_verts, f_faces + e_faces + v_faces


def rotate_xyz(pt, ax, ay, az):
    x, y, z = pt
    rx, ry, rz = math.radians(ax), math.radians(ay), math.radians(az)

    y1 = y * math.cos(rx) - z * math.sin(rx)
    z1 = y * math.sin(rx) + z * math.cos(rx)

    x2 = x * math.cos(ry) + z1 * math.sin(ry)
    z2 = -x * math.sin(ry) + z1 * math.cos(ry)

    x3 = x2 * math.cos(rz) - y1 * math.sin(rz)
    y3 = x2 * math.sin(rz) + y1 * math.cos(rz)

    return x3, y3, z2


class SurfacesApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Лабораторная работа №12 - Поверхности Безье и Ду-Сабина")
        self.root.geometry("1200x720")

        self.ax = 25.0
        self.ay = -35.0
        self.az = 0.0
        self.zoom = 1.0
        self.last_mouse = None

        self.rows = 4
        self.cols = 4
        self.grid = []
        self.ds_verts = []
        self.ds_faces = []
        self.ds_level = 0

        self.surf_type = tk.StringVar(value="bezier")
        self.show_ctrl = tk.BooleanVar(value=True)
        self.show_refined = tk.BooleanVar(value=True)

        top = tk.Frame(root, padx=8, pady=6)
        top.pack(side=tk.TOP, fill=tk.X)

        f_type = tk.LabelFrame(top, text="Тип поверхности", padx=6, pady=4)
        f_type.pack(side=tk.LEFT, padx=4, fill=tk.Y)
        tk.Radiobutton(f_type, text="Поверхность Безье (п. 4)", variable=self.surf_type, value="bezier", command=self.draw).pack(anchor="w")
        tk.Radiobutton(f_type, text="Поверхность Ду-Сабина (п. 5)", variable=self.surf_type, value="doosabin", command=self.draw).pack(anchor="w")

        f_grid = tk.LabelFrame(top, text="Сетка вершин", padx=6, pady=4)
        f_grid.pack(side=tk.LEFT, padx=4, fill=tk.Y)

        r_row = tk.Frame(f_grid)
        r_row.pack(anchor="w")
        tk.Label(r_row, text="N:").pack(side=tk.LEFT)
        self.spin_n = tk.Spinbox(r_row, from_=3, to=7, width=3)
        self.spin_n.delete(0, tk.END)
        self.spin_n.insert(0, "4")
        self.spin_n.pack(side=tk.LEFT, padx=2)

        tk.Label(r_row, text="M:").pack(side=tk.LEFT)
        self.spin_m = tk.Spinbox(r_row, from_=3, to=7, width=3)
        self.spin_m.delete(0, tk.END)
        self.spin_m.insert(0, "4")
        self.spin_m.pack(side=tk.LEFT, padx=2)

        b_row = tk.Frame(f_grid)
        b_row.pack(pady=(4, 0))
        tk.Button(b_row, text="Создать сетку", command=self.generate_grid).pack(side=tk.LEFT, padx=2)
        tk.Button(b_row, text="Очистить", command=self.clear_grid).pack(side=tk.LEFT, padx=2)

        f_params = tk.LabelFrame(top, text="Разбиение / Уточнение", padx=6, pady=4)
        f_params.pack(side=tk.LEFT, padx=4, fill=tk.Y)

        p_row1 = tk.Frame(f_params)
        p_row1.pack(anchor="w")
        tk.Label(p_row1, text="Шаг Безье:").pack(side=tk.LEFT)
        self.div_slider = tk.Scale(p_row1, from_=6, to=24, resolution=2, orient=tk.HORIZONTAL, length=100, command=lambda _: self.draw())
        self.div_slider.set(14)
        self.div_slider.pack(side=tk.LEFT)

        p_row2 = tk.Frame(f_params)
        p_row2.pack(anchor="w", pady=(2, 0))
        tk.Button(p_row2, text="Шаг Ду-Сабина (+1)", command=self.step_ds).pack(side=tk.LEFT, padx=2)
        tk.Button(p_row2, text="Сброс шагов", command=self.reset_ds).pack(side=tk.LEFT, padx=2)

        f_view = tk.LabelFrame(top, text="Отображение (п. 6)", padx=6, pady=4)
        f_view.pack(side=tk.LEFT, padx=4, fill=tk.Y)
        tk.Checkbutton(f_view, text="Исходный полигон", variable=self.show_ctrl, command=self.draw).pack(anchor="w")
        tk.Checkbutton(f_view, text="Уточненные вершины", variable=self.show_refined, command=self.draw).pack(anchor="w")

        f_rot = tk.LabelFrame(top, text="Вращение 3D", padx=6, pady=4)
        f_rot.pack(side=tk.LEFT, padx=4, fill=tk.Y)
        rot_row = tk.Frame(f_rot)
        rot_row.pack(pady=6)
        for name, idx in [("X", 0), ("Y", 1), ("Z", 2)]:
            tk.Label(rot_row, text=f"{name}:").pack(side=tk.LEFT, padx=(3, 1))
            tk.Button(rot_row, text="+", width=2, command=lambda a=idx: self.turn(a, 15)).pack(side=tk.LEFT)
            tk.Button(rot_row, text="-", width=2, command=lambda a=idx: self.turn(a, -15)).pack(side=tk.LEFT)
        tk.Button(rot_row, text="Сброс", command=self.reset_angles).pack(side=tk.LEFT, padx=(5, 0))

        self.canvas = tk.Canvas(root, bg="white")
        self.canvas.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)

        self.canvas.bind("<Configure>", lambda _: self.draw())
        self.canvas.bind("<Button-1>", self.on_mouse_down)
        self.canvas.bind("<B1-Motion>", self.on_mouse_drag)
        self.canvas.bind("<MouseWheel>", self.on_wheel)

        self.draw()

    def generate_grid(self):
        try:
            self.rows = max(3, min(7, int(self.spin_n.get())))
            self.cols = max(3, min(7, int(self.spin_m.get())))
        except ValueError:
            self.rows, self.cols = 4, 4

        spacing = 240.0 / max(1, self.cols - 1)
        new_grid = []
        for i in range(self.rows):
            row = []
            for j in range(self.cols):
                x = -120.0 + j * spacing
                z = -120.0 + i * spacing
                y = random.uniform(-85.0, 85.0)
                row.append((x, y, z))
            new_grid.append(row)

        self.grid = new_grid
        self.reset_ds()

    def clear_grid(self):
        self.grid = []
        self.ds_verts = []
        self.ds_faces = []
        self.ds_level = 0
        self.draw()

    def reset_ds(self):
        self.ds_verts, self.ds_faces = grid_to_mesh(self.grid)
        self.ds_level = 0
        self.draw()

    def step_ds(self):
        if not self.grid:
            messagebox.showinfo("Нет данных", "Сначала нажмите «Создать сетку».")
            return
        if self.ds_level >= 4:
            messagebox.showinfo("Ограничение", "Достигнут максимальный уровень разбиения (4).")
            return
        self.ds_verts, self.ds_faces = doo_sabin_step(self.ds_verts, self.ds_faces)
        self.ds_level += 1
        self.draw()

    def turn(self, axis, deg):
        if axis == 0:
            self.ax = (self.ax + deg) % 360
        elif axis == 1:
            self.ay = (self.ay + deg) % 360
        else:
            self.az = (self.az + deg) % 360
        self.draw()

    def reset_angles(self):
        self.ax = 25.0
        self.ay = -35.0
        self.az = 0.0
        self.zoom = 1.0
        self.draw()

    def on_mouse_down(self, event):
        self.last_mouse = (event.x, event.y)

    def on_mouse_drag(self, event):
        if self.last_mouse:
            dx = event.x - self.last_mouse[0]
            dy = event.y - self.last_mouse[1]
            self.ay = (self.ay + dx * 0.5) % 360
            self.ax = (self.ax + dy * 0.5) % 360
            self.last_mouse = (event.x, event.y)
            self.draw()

    def on_wheel(self, event):
        if event.delta > 0:
            self.zoom = min(2.5, self.zoom * 1.1)
        else:
            self.zoom = max(0.4, self.zoom / 1.1)
        self.draw()

    def project(self, pt, cx, cy):
        x, y, z = rotate_xyz(pt, self.ax, self.ay, self.az)
        fov = 600.0
        scale = (fov / (fov + z + 300.0)) * self.zoom
        return cx + x * scale, cy - y * scale

    def draw(self):
        self.canvas.delete("all")
        w = self.canvas.winfo_width() or 1160
        h = self.canvas.winfo_height() or 580
        cx, cy = w / 2, h / 2

        mode = self.surf_type.get()
        if mode == "bezier":
            div = self.div_slider.get()
            title = f"ПОВЕРХНОСТЬ БЕЗЬЕ (сетка {self.rows}x{self.cols}, разбиение {div})"
        else:
            title = f"ПОВЕРХНОСТЬ ДУ-САБИНА (сетка {self.rows}x{self.cols}, уровень уточнения {self.ds_level})"

        self.canvas.create_text(w / 2, 22, text=title, font=("Arial", 12, "bold"))
        self.canvas.create_text(w / 2, h - 16, text="Вращение: ЛКМ по холсту | Масштаб: колесико мыши", fill="gray")

        if not self.grid:
            self.canvas.create_text(cx, cy, text="Нажмите «Создать сетку» на верхней панели", font=("Arial", 11), fill="gray")
            return

        if mode == "bezier":
            div = self.div_slider.get()
            surf = evaluate_bezier_surface(self.grid, div, div)
            rs = len(surf)
            cs = len(surf[0])

            for i in range(rs):
                pts = [self.project(surf[i][j], cx, cy) for j in range(cs)]
                flat = [c for p in pts for c in p]
                self.canvas.create_line(*flat, fill="#2563eb", width=1.5)

            for j in range(cs):
                pts = [self.project(surf[i][j], cx, cy) for i in range(rs)]
                flat = [c for p in pts for c in p]
                self.canvas.create_line(*flat, fill="#2563eb", width=1.5)

            if self.show_refined.get():
                for i in range(rs):
                    for j in range(cs):
                        px, py = self.project(surf[i][j], cx, cy)
                        self.canvas.create_oval(px - 2, py - 2, px + 2, py + 2, fill="#1d4ed8", outline="")

        else:
            proj_v = [self.project(v, cx, cy) for v in self.ds_verts]
            for face in self.ds_faces:
                k = len(face)
                for idx in range(k):
                    p1 = proj_v[face[idx]]
                    p2 = proj_v[face[(idx + 1) % k]]
                    self.canvas.create_line(p1[0], p1[1], p2[0], p2[1], fill="#15803d", width=1.6)

            if self.show_refined.get():
                for px, py in proj_v:
                    self.canvas.create_oval(px - 3, py - 3, px + 3, py + 3, fill="#16a34a", outline="white")

        if self.show_ctrl.get():
            gn = len(self.grid)
            gm = len(self.grid[0])
            for i in range(gn):
                for j in range(gm):
                    p0 = self.project(self.grid[i][j], cx, cy)
                    if j + 1 < gm:
                        pr = self.project(self.grid[i][j + 1], cx, cy)
                        self.canvas.create_line(p0[0], p0[1], pr[0], pr[1], fill="red", dash=(4, 3), width=1.2)
                    if i + 1 < gn:
                        pd = self.project(self.grid[i + 1][j], cx, cy)
                        self.canvas.create_line(p0[0], p0[1], pd[0], pd[1], fill="red", dash=(4, 3), width=1.2)
                    self.canvas.create_oval(p0[0] - 4, p0[1] - 4, p0[0] + 4, p0[1] + 4, fill="red", outline="black")


if __name__ == "__main__":
    root = tk.Tk()
    SurfacesApp(root)
    root.mainloop()
